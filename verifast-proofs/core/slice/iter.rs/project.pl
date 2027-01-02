# Put the executable bodies from rustc's expansion of the annotated crate
# back into the complete, independently expanded snapshot. This only prepares
# inputs. The stock refinement checker must accept the resulting crate.
use strict;
use warnings;

sub read_file {
    open my $fh, '<', $_[0] or die "$_[0]: $!";
    local $/;
    return <$fh>;
}

my ($snapshot, $proof, $manifest) = map { read_file($_) } @ARGV;
my %expected = map { $_ => 1 } $manifest =~ /^(?:cursors|std)::(\w+::\w+)$/mg;
my $type = qr/Iter(?:Mut)?|R?Chunks(?:Exact)?Mut/;

# Both inputs are pretty-printed by the same rustc. Retain word boundaries.
sub compact {
    my ($s) = @_;
    $s =~ s/^\s*\/\/[^\n]*//mg;
    $s =~ s/\s+/ /g;
    $s =~ s/(?<!\w) | (?!\w)//g;
    return $s;
}

my %bodies;
my %layouts;
while ($proof =~ /^    pub struct ($type)([^{]+\{.*?^    \})/msg) {
    my ($name, $decl) = ($1, $2);
    die "duplicate proof layout $name\n" if $layouts{$name}++;
    my ($actual) = $snapshot =~ /^        pub struct \Q$name\E([^{]+\{.*?^        \})/ms;
    die "layout mismatch for $name\n" unless defined $actual && compact($actual) eq compact($decl);
}
die "missing iterator layout\n" unless keys(%layouts) == 6;
while ($proof =~ /^    impl<'a, T: crate::core::marker::Sized> ($type)<'a, T> \{(.*?)^    \}/msg) {
    my ($name, $src) = ($1, $2);
    while ($src =~ /^        unsafe fn (\w+)([^{]+)(\{(?:[^{}]++|(?3))*\})/mg) {
        my ($method, $sig, $body) = ($1, $2, $3);
        my $key = "$name\::$method";
        die "unexpected or duplicated $key\n" unless delete $expected{$key};
        # Name the otherwise elided receiver lifetime for ghost arguments.
        $sig =~ s/^<'b>\(&'b /(&/;
        $sig =~ s/-> &'b /-> &/;
        if ($name =~ /Chunks/ && $method eq 'len') {
            die "unexpected default len for $key\n" unless
                compact($sig.$body) eq compact('(&self) -> usize { let length = self.size_hint().0; length }')
                && $snapshot =~ /fn len\(&self\) -> usize \{\s*self\.size_hint\(\)\.0\s*\}/;
            next;
        }
        if ($method =~ /^advance/) {
            die "unexpected map_or operation in $key\n" unless
                $body =~ /NonZero::new\(n - advance\)\.map_or\(Ok\(\(\)\), Err\)/;
        }
        # The empty literal loses its metadata in the MIR translator.
        $body =~ s/empty::<T>\(\)/&mut []/g if $name =~ /Chunks/ && $method =~ /^nth/;
        # Undo tail-expression locals for ghost commands. In particular the
        # checker has no comparison for &raw mut field-place instructions.
        if ($name =~ /^Iter/) {
            $body =~ s/let answer = (Some\([^;]+\));\s*answer\b/$1/ if $method =~ /^(nth|next)/;
            $body =~ s/(\*len = 0|self\.ptr = \*end|\*end = self\.ptr);/$1/g if $method =~ /^nth/;
            if ($method eq 'pre_dec_end') {
                $body =~ s/let saved = \*end;\s*saved\b/*end/;
                $body =~ s/let answer =\s*\{(.*?)\};\s*answer\b/{$1}/s;
            }
            if ($method eq 'post_inc_start') {
                $body =~ s/(\*len = crate::intrinsics::unchecked_sub\(\*len, offset\)|self\.ptr = self\.ptr\.add\(offset\));/$1/g;
            }
        }
        $bodies{$key} = [$sig, $body];
    }
}
die "missing proof input for $_\n" for keys %expected;

my %edits;
while ($snapshot =~ /^        impl<[^>]+> (?:(?:Iterator|DoubleEndedIterator|ExactSizeIterator|fmt::Debug) for )?($type)<'[a_], T> \{(.*?)^        \}/msg) {
    my ($name, $src, $base) = ($1, $2, $-[2]);
    while ($src =~ /^            (?:pub(?:\(super\))? )?(?:const )?(?:unsafe )?fn (\w+)([^{]+)(\{(?:[^{}]++|(?3))*\})/mg) {
        my ($method, $sig, $body, $pos) = ($1, $2, $3, $base+$-[3]);
        my $key = "$name\::$method";
        next unless my $pair = delete $bodies{$key};
        my ($proof_sig, $code) = @$pair;
        my $item = $name eq 'Iter' ? "&'a T" : $name eq 'IterMut' ? "&'a mut T" : "&'a mut [T]";
        $sig =~ s/Self::Item/$item/g;
        die "signature mismatch for $key\n$sig\n$proof_sig\n" unless compact($sig) eq compact($proof_sig);
        next if compact($code) eq compact($body);
        $edits{$pos} = [length($body), $code];
    }
}
die "missing production method $_\n" for keys %bodies;
for my $pos (sort { $b <=> $a } keys %edits) {
    my ($n, $code) = @{$edits{$pos}};
    substr($snapshot, $pos, $n) = $code;
}
print $snapshot;
