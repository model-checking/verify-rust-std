use strict;
use warnings;

my ($kind, $path) = @ARGV;
die "Expected write|value and a caller fixture path\n"
    unless defined $path && ($kind eq 'write' || $kind eq 'value');
open my $input, '<', $path or die "Cannot read $path: $!\n";
local $/;
my $text = <$input>;
my $needle = 'unsafe { atomic_store::<u8, false>(ptr as *mut u8, value as u8, Ordering::Relaxed); }';
my $replacement = $kind eq 'write'
    ? 'unsafe { *ptr = value; }'
    : 'unsafe { atomic_store::<u8, false>(ptr as *mut u8, 2, Ordering::Relaxed); }';
my $count = ($text =~ s/\Q$needle\E/$replacement/g);
die "Expected exactly one bool-store mutation site, found $count\n"
    unless $count == 1;
print $text;
