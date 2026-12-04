//  ATOMS.rs
//    by Lut99
//
//  Description:
//!   Defines parser tests for datalog atoms.
//

use ast_toolkit2::loc::Loc;
use ast_toolkit2::nibble::error::{Needed, NibbleError};
use ast_toolkit2::nibble::{Parsable as _, Slice};
use ast_toolkit2::punct::{Punctuated, punct};

use crate::ast::{Atom, Comma, Fact, FactArgs, Ident, Parens, ParensClose, ParensOpen, Var};


/***** TESTS *****/
#[test]
fn test_parse_atom() {}

#[test]
fn test_parse_fact() {}

#[test]
fn test_parse_fact_args() {
    let input1 = Slice::with_raw_id(0, b"()");
    let input2 = Slice::with_raw_id(0, b"(foo)");
    let input3 = Slice::with_raw_id(0, b"(Bar, baz)");
    let input4 = Slice::with_raw_id(0, b"foo");
    let input5 = Slice::with_raw_id(0, b"(foo bar)");
    let input6 = Slice::with_raw_id(0, b"(#)");
    let input7 = Slice::with_raw_id(0, b"");

    assert_eq!(
        FactArgs::parse(input1).unwrap(),
        (
            FactArgs {
                args: Parens {
                    open:    ParensOpen(Loc::encapsulate_range(0, ..1)),
                    content: Punctuated::new(),
                    close:   ParensClose(Loc::encapsulate_range(0, 1..2)),
                },
            },
            input1.slice(2..)
        )
    );
    assert_eq!(
        FactArgs::parse(input2).unwrap(),
        (
            FactArgs {
                args: Parens {
                    open:    ParensOpen(Loc::encapsulate_range(0, ..1)),
                    content: punct![Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 1..4) }, args: None })],
                    close:   ParensClose(Loc::encapsulate_range(0, 4..5)),
                },
            },
            input2.slice(5..)
        )
    );
    assert_eq!(
        FactArgs::parse(input3).unwrap(),
        (
            FactArgs {
                args: Parens {
                    open:    ParensOpen(Loc::encapsulate_range(0, ..1)),
                    content: punct![
                        Atom::Var(Ident { value: "Bar".into(), loc: Loc::encapsulate_range(0, 1..4) }),
                        Comma(Loc::encapsulate_range(0, 4..5)),
                        Atom::Fact(Fact { ident: Ident { value: "baz".into(), loc: Loc::encapsulate_range(0, 6..9) }, args: None })
                    ],
                    close:   ParensClose(Loc::encapsulate_range(0, 9..10)),
                },
            },
            input3.slice(10..)
        )
    );
    assert!(matches!(FactArgs::parse(input4), Err(NibbleError::Unmatched(_, _))));
    assert!(matches!(FactArgs::parse(input5), Err(NibbleError::Unmatched(_, _))));
    assert!(matches!(FactArgs::parse(input6), Err(NibbleError::Unmatched(_, _))));
    assert!(matches!(FactArgs::parse(input7), Err(NibbleError::NotEnough(_, _, _))));
}

#[test]
fn test_parse_ident() {
    let input1 = Slice::with_raw_id(0, b"foo");
    let input2 = Slice::with_raw_id(0, b"Bar");
    let input3 = Slice::with_raw_id(0, b"   baz");
    let input4 = Slice::with_raw_id(0, b"()");
    let input5 = Slice::with_raw_id(0, b"");

    assert_eq!(Ident::parse(input1), Ok((Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, ..3) }, input1.slice(3..))));
    assert_eq!(
        Ident::parse(input2),
        Err(NibbleError::Unmatched("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", Loc::encapsulate_range(0, ())))
    );
    assert_eq!(Ident::parse(input3), Ok((Ident { value: "baz".into(), loc: Loc::encapsulate_range(0, 3..6) }, input3.slice(6..))));
    assert_eq!(
        Ident::parse(input4),
        Err(NibbleError::Unmatched("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", Loc::encapsulate_range(0, ())))
    );
    assert_eq!(
        Ident::parse(input5),
        Err(NibbleError::NotEnough("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", Needed::AtLeast(1), Loc::encapsulate_range(0, ())))
    );
}

#[test]
fn test_parse_var() {
    let input1 = Slice::with_raw_id(0, b"foo");
    let input2 = Slice::with_raw_id(0, b"Bar");
    let input3 = Slice::with_raw_id(0, b"   Baz");
    let input4 = Slice::with_raw_id(0, b"()");
    let input5 = Slice::with_raw_id(0, b"");

    assert_eq!(Var::parse(input1), Err(NibbleError::Unmatched("a literal matching the regex \"^[A-Z][a-zA-Z0-9]+\"", Loc::encapsulate_range(0, ()))));
    assert_eq!(Var::parse(input2), Ok((Var { value: "Bar".into(), loc: Loc::encapsulate_range(0, ..3) }, input2.slice(3..))));
    assert_eq!(Var::parse(input3), Ok((Var { value: "Baz".into(), loc: Loc::encapsulate_range(0, 3..6) }, input3.slice(6..))));
    assert_eq!(Var::parse(input4), Err(NibbleError::Unmatched("a literal matching the regex \"^[A-Z][a-zA-Z0-9]+\"", Loc::encapsulate_range(0, ()))));
    assert_eq!(
        Var::parse(input5),
        Err(NibbleError::NotEnough("a literal matching the regex \"^[A-Z][a-zA-Z0-9]+\"", Needed::AtLeast(1), Loc::encapsulate_range(0, ())))
    );
}
