#!/usr/bin/env python3
"""Guarded native Char body correspondence; this is not a semantic MIR refiner."""
import argparse
import hashlib
import json
import re
from pathlib import Path

RAW_SHA = 'f398ddcfc9e1f30afe5c94ece213cc475a2fffa989f84968869f8f84fc234586'
METHODS = {
    'utf8_size': "impl CharSearcher<'_> {",
    'haystack': "unsafe impl<'a> Searcher<'a> for CharSearcher<'a> {",
    'next': "unsafe impl<'a> Searcher<'a> for CharSearcher<'a> {",
    'next_match': "unsafe impl<'a> Searcher<'a> for CharSearcher<'a> {",
    'next_back': "unsafe impl<'a> ReverseSearcher<'a> for CharSearcher<'a> {",
    'next_match_back': "unsafe impl<'a> ReverseSearcher<'a> for CharSearcher<'a> {",
}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def digest_text(text):
    return hashlib.sha256(text.encode()).hexdigest()

def uncomment(text):
    # Nested Rust block comments include all block-style ghost annotations.
    out = []
    i = 0
    while i < len(text):
        if text.startswith('//', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
            out.append('\n')
        elif text.startswith('/*', i):
            depth = 1
            i += 2
            while depth:
                if i >= len(text):
                    raise ValueError('Unterminated block comment')
                if text.startswith('/*', i):
                    depth += 1
                    i += 2
                elif text.startswith('*/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(' ')
        elif text[i] == '"':
            start = i
            i += 1
            while i < len(text):
                if text[i] == '\\':
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(text[start:i])
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)

def body(source, name, anchor):
    pos = source.index(anchor)
    pos = source.index('fn '+name+'(', pos)
    begin = source.index('{', pos)
    level = 1
    end = begin + 1
    while level:
        if source[end] == '{':
            level += 1
        elif source[end] == '}':
            level -= 1
        end += 1
    return re.sub(r'\s+', '', source[begin:end])

def check(root, source=None):
    native = root/'inputs/pattern_native.rs'
    candidate = source or root/'char_only/verified/str/pattern.rs'
    if sha(native) != RAW_SHA:
        raise ValueError('Pinned raw native Pattern input changed')
    raw = uncomment(native.read_text())
    proof = uncomment(candidate.read_text())
    evidence = {}
    for name, anchor in METHODS.items():
        expected = body(raw, name, anchor)
        actual = body(proof, name, anchor)
        normalized = actual
        adapters = []
        if name in ('next', 'next_back'):
            old = 'iter.as_str().len()'
            if normalized.count(old) != 2 or expected.count('iter.iter.len()') != 2:
                raise ValueError('Unexpected length-accessor adapter count: '+name)
            normalized = normalized.replace(old, 'iter.iter.len()')
            adapters.append({'name':'private Chars remaining-length accessor', 'sites':2,
                             'from':'iter.iter.len()', 'to':'iter.as_str().len()',
                             'origin':'inherited CH20 source alignment'})
        if name in ('next_match', 'next_match_back'):
            adapted = 'if*slice==*unsafe{char_encoded_prefix__VeriFast_wrapper(&self.utf8_encoded,self.utf8_size())}{'
            original = 'ifslice==&self.utf8_encoded[0..self.utf8_size()]{'
            if normalized.count(adapted) != 1 or expected.count(original) != 1:
                raise ValueError('Unexpected comparison/prefix adapter count: '+name)
            normalized = normalized.replace(adapted, original)
            adapters.append({'name':'reference equality and bounded prefix', 'sites':1,
                             'from':original, 'to':adapted,
                             'boundary':'body-checked helpers and reviewed native forwarding/index source laws'})
        if normalized != expected:
            raise ValueError('Unrecorded executable body change: '+name)
        evidence[name] = {'native_compact_body_sha256':digest_text(expected),
                          'proof_compact_body_sha256':digest_text(actual),
                          'normalized_body_sha256':digest_text(normalized),
                          'adapters':adapters, 'status':'MATCH'}
    for name in ('char_encoded_prefix__VeriFast_wrapper','byte_slice_reference_eq_forwarding'):
        if len(re.findall(r'\bunsafe\s+fn\s+'+re.escape(name)+r'\b', proof)) != 1:
            raise ValueError('Missing or duplicate checked helper: '+name)
    return {'status':'PASS', 'source_sha256':sha(candidate), 'native_sha256':sha(native),
            'methods':evidence, 'scope':'Six selected native method bodies only. Comment/whitespace normalization plus exactly four inherited length-accessor and two comparison/prefix sites. Semantic validity of adapters is a separate checked/reviewed boundary; this guard is not an unnormalized MIR proof.'}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--source')
    ap.add_argument('--output')
    args = ap.parse_args()
    root = Path(__file__).resolve().parent
    result = check(root, Path(args.source).resolve() if args.source else None)
    out = Path(args.output).resolve() if args.output else root/'SOURCE_BINDING.json'
    out.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status':result['status'], 'methods':list(result['methods'])}))

if __name__ == '__main__':
    main()
