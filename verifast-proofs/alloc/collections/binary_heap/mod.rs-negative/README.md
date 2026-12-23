# Negative tests of the Challenge 31 proof (`../mod.rs`)

Each patch in `mutants/` breaks the proof of `../mod.rs/verified` in one place, and `verify.sh` checks that it is refused, with debug
assertions on and with them off, by an error that comes while VeriFast verifies the function that the patch names (not from parsing
or type checking). `P-` patches break a contract (a false postcondition, or a precondition wider than the library's safety condition);
`C-` patches plant a bug in the code. Two of each kind per function: `Hole::new`, `Hole::get`, `Hole::move_to` and `Drop for Hole`.

    bash build-verifast.sh DIR   # in ../mod.rs
    PATH=DIR/bin:$PATH bash verify.sh [NAME-PREFIX]
