//  TOKENS.rs
//    by Lut99
//
//  Created:
//    18 Mar 2024, 12:04:42
//  Last edited:
//    28 Nov 2024, 17:00:01
//  Auto updated?
//    Yes
//
//  Description:
//!   Defines parsers for $Datalog^\neg$ keywords.
//

use ast_toolkit2::loc::Loc;
use ast_toolkit2::nibble::error::Needed;
use ast_toolkit2::nibble::macros::CutError;
use ast_toolkit2::nibble::macros::seqs::*;
use ast_toolkit2::nibble::{NibbleError, Parsable as _, Slice};

use crate::ast::{Arrow, Comma, Dot, Not, Parens, ParensClose, ParensOpen};


/***** HELPER MACROS *****/
macro_rules! token_punct_impl {
    ($ty:ident, $val:literal) => {
        let input1 = Slice::with_raw_id(0, $val.as_bytes());
        let input2 = Slice::with_raw_id(0, concat!($val, "foo").as_bytes());
        let input3 = Slice::with_raw_id(0, concat!("  ", $val).as_bytes());
        let input4 = Slice::with_raw_id(0, "foo".as_bytes());
        let input5 = Slice::with_raw_id(0, "".as_bytes());
        assert_eq!($ty::parse(input1), Ok(($ty(Loc::encapsulate_range(0, ..$val.len())), input1.slice($val.len()..))));
        assert_eq!($ty::parse(input2), Ok(($ty(Loc::encapsulate_range(0, ..$val.len())), input2.slice($val.len()..))));
        assert_eq!($ty::parse(input3), Ok(($ty(Loc::encapsulate_range(0, 2..2 + $val.len())), input3.slice(2 + $val.len()..))));
        assert_eq!($ty::parse(input4), Err(NibbleError::Unmatched(concat!("\"", $val, "\""), Loc::encapsulate_range(0, ..$val.len()))));
        assert_eq!(
            $ty::parse(input5),
            Err(NibbleError::NotEnough(concat!("\"", $val, "\""), Needed::Bounded($val.len(), $val.len()), Loc::encapsulate_range(0, ())))
        );
    };
}





/***** TESTS *****/
#[test]
fn test_parse_arrow() {
    token_punct_impl!(Arrow, "->");
}
#[test]
fn test_parse_comma() {
    token_punct_impl!(Comma, ",");
}
#[test]
fn test_parse_dot() {
    token_punct_impl!(Dot, ".");
}
#[test]
fn test_parse_not() {
    let input1 = Slice::with_raw_id(0, b"not");
    let input2 = Slice::with_raw_id(0, b"notfoo");
    let input3 = Slice::with_raw_id(0, b"  not");
    let input4 = Slice::with_raw_id(0, b"foo");
    let input5 = Slice::with_raw_id(0, b"");
    assert_eq!(Not::parse(input1), Ok((Not(Loc::encapsulate_range(0, ..3)), input1.slice(3..))));
    assert_eq!(Not::parse(input2), Err(NibbleError::Unmatched("\"not\"", Loc::encapsulate_range(0, 3..3))));
    assert_eq!(Not::parse(input3), Ok((Not(Loc::encapsulate_range(0, 2..5)), input3.slice(5..))));
    assert_eq!(Not::parse(input4), Err(NibbleError::Unmatched("\"not\"", Loc::encapsulate_range(0, ..3))));
    assert_eq!(Not::parse(input5), Err(NibbleError::NotEnough("\"not\"", Needed::Bounded(3, 3), Loc::encapsulate_range(0, ()))));
}
#[test]
fn test_parse_parens() {
    let input1 = Slice::with_raw_id(0, b"(.)");
    let input2 = Slice::with_raw_id(0, b".)");
    let input3 = Slice::with_raw_id(0, b"(.a");
    let input4 = Slice::with_raw_id(0, b"()");
    let input5 = Slice::with_raw_id(0, b"");
    assert_eq!(
        Parens::<Dot>::parse(input1),
        Ok((
            Parens {
                open:    ParensOpen(Loc::encapsulate_range(0, ..1)),
                content: Dot(Loc::encapsulate_range(0, 1..2)),
                close:   ParensClose(Loc::encapsulate_range(0, 2..3)),
            },
            input1.slice(3..)
        ))
    );
    assert_eq!(Parens::<Dot>::parse(input2), Err(NibbleError::Unmatched(SeqFormatter3("\"(\"", "\".\"", "\")\""), Loc::encapsulate_range(0, ..1))));
    assert_eq!(
        Parens::<Dot>::parse(input3),
        Err(NibbleError::Error(Error3::Parser3(CutError(NibbleError::Unmatched("\")\"", Loc::encapsulate_range(0, 2..3))))))
    );
    assert_eq!(
        Parens::<Dot>::parse(input4),
        Err(NibbleError::Error(Error3::Parser2(CutError(NibbleError::Unmatched("\".\"", Loc::encapsulate_range(0, 1..2))))))
    );
    assert_eq!(
        Parens::<Dot>::parse(input5),
        Err(NibbleError::NotEnough(SeqFormatter3("\"(\"", "\".\"", "\")\""), Needed::Bounded(1, 1), Loc::encapsulate_range(0, ())))
    );
}
#[test]
fn test_parse_parens_close() {
    token_punct_impl!(ParensClose, ")");
}
#[test]
fn test_parse_parens_open() {
    token_punct_impl!(ParensOpen, "(");
}
