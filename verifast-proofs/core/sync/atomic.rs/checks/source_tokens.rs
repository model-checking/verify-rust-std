#![feature(rustc_private)]
extern crate rustc_driver;
extern crate rustc_lexer;

use rustc_lexer::{FrontmatterAllowed, TokenKind, tokenize};
use std::{env, fs, process};

fn tokens(source: &str) -> Vec<(&str, bool)> {
    let mut offset = 0;
    let mut result = Vec::new();
    let mut previous_punctuation = None;
    for token in tokenize(source, FrontmatterAllowed::No) {
        let start = offset;
        offset += token.len as usize;
        let text = &source[start..offset];
        match token.kind {
            TokenKind::Whitespace => continue,
            TokenKind::LineComment { doc_style: None } if text.starts_with("//@") => continue,
            TokenKind::BlockComment {
                doc_style: None,
                terminated: true,
            } if text.starts_with("/*@") && text.ends_with("@*/") => continue,
            _ => {}
        }
        // Keep joint operators such as >>, ::, != and +=. A semicolon
        // following a never type is still a separate token in both sources.
        let punctuation = text.len() == 1 && "=<>!+-*/%^&|.:".contains(text);
        let joint = punctuation && previous_punctuation == Some(start);
        result.push((text, joint));
        previous_punctuation = punctuation.then_some(offset);
    }
    result
}

fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(
        args.len(),
        3,
        "expected production and annotated source paths"
    );
    let a = fs::read_to_string(&args[1]).unwrap();
    let b = fs::read_to_string(&args[2]).unwrap();
    let left = tokens(&a);
    let right = tokens(&b);
    if left != right {
        let index = left
            .iter()
            .zip(&right)
            .position(|(a, b)| a != b)
            .unwrap_or(left.len().min(right.len()));
        eprintln!(
            "{} token {index} differs: {:?} / {:?}",
            args[1],
            left.get(index),
            right.get(index)
        );
        process::exit(1);
    }
    println!("{} tokens match in {}", left.len(), args[1]);
}
