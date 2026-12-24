#!/usr/bin/env python3
"""Serialize fresh MIR production and consumption without reusing compiler output.

Every invocation executes the pinned native exporter with the received arguments
and environment. Its stderr remains inherited. Successful stdout is compressed
into a temporary spool, then decompressed verbatim only after that process exits.
No MIR is edited, inferred, substituted, or reused from a previous invocation.
"""
from pathlib import Path
import gzip
import hashlib
import json
import os
import resource
import subprocess
import sys
import tempfile
import time

NATIVE_SHA256 = '735481e5986c22f9e731a9e6ac19348dfd49ea487c9d5e629ca97cf7f6a2cbbe'


def sha(path):
    value = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            value.update(block)
    return value.hexdigest()


def main():
    native = Path(os.environ.get('CH24_NATIVE_EXPORTER',
                  str(Path(__file__).absolute().with_name('vf-rust-mir-exporter.native'))))
    if sha(native) != NATIVE_SHA256:
        raise SystemExit('Native MIR exporter hash mismatch; refusing to run')
    command = [str(native), *sys.argv[1:]]
    record = {'native_sha256': NATIVE_SHA256, 'command': command, 'cwd': os.getcwd(),
              'mode': 'fresh-export-then-byte-preserving-spool', 'cache_reused': False}
    started = time.monotonic()
    exported = hashlib.sha256()
    replayed = hashlib.sha256()
    exported_bytes = 0
    replayed_bytes = 0
    receipt_dir = os.environ.get('CH24_EXPORTER_RECEIPT_DIR')
    with tempfile.TemporaryFile(mode='w+b', prefix='ch24_fresh_mir_',
                                dir=os.environ.get('CH24_MIR_SPOOL_DIR')) as spool:
        child = subprocess.Popen(command, stdout=subprocess.PIPE)
        try:
            with gzip.GzipFile(fileobj=spool, mode='wb', compresslevel=1, mtime=0) as compressed:
                while True:
                    block = child.stdout.read(1024 * 1024)
                    if not block:
                        break
                    exported.update(block)
                    exported_bytes += len(block)
                    compressed.write(block)
            child.stdout.close()
            result = child.wait()
        except BaseException:
            child.terminate()
            child.wait()
            raise
        record.update(native_exit_code=result, exported_bytes=exported_bytes,
                      exported_sha256=exported.hexdigest(), compressed_bytes=spool.tell(),
                      producer_max_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        if result == 0:
            spool.seek(0)
            with gzip.GzipFile(fileobj=spool, mode='rb') as compressed:
                for block in iter(lambda: compressed.read(1024 * 1024), b''):
                    replayed.update(block)
                    replayed_bytes += len(block)
                    sys.stdout.buffer.write(block)
            sys.stdout.buffer.flush()
            record.update(replayed_bytes=replayed_bytes, replayed_sha256=replayed.hexdigest())
            if exported_bytes != replayed_bytes or exported.digest() != replayed.digest():
                raise SystemExit('MIR spool byte equality failed')
        elif result < 0:
            print(f'Native MIR exporter killed with signal {-result}; no buffered MIR accepted',
                  file=sys.stderr)
        record['elapsed_seconds'] = round(time.monotonic() - started, 3)
        if receipt_dir:
            destination = Path(receipt_dir)
            destination.mkdir(parents=True, exist_ok=True)
            (destination / f'export_{time.time_ns()}_{os.getpid()}.json').write_text(
                json.dumps(record, indent=2) + '\n')
        return result if result >= 0 else 128 - result


if __name__ == '__main__':
    raise SystemExit(main())
