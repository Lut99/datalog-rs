//  LITERALS.rs
//    by Lut99
//
//  Description:
//!   Defines parser tests for datalog literals.
//

use ast_toolkit2::loc::Loc;
use ast_toolkit2::nibble::error::Needed;
use ast_toolkit2::nibble::impls::option::OptionFormatter;
use ast_toolkit2::nibble::macros::seqs::*;
use ast_toolkit2::nibble::{NibbleError, Parsable as _, Slice};
use ast_toolkit2::punct::{Punctuated, punct};

use crate::ast::{Atom, Fact, FactArgs, Ident, Literal, NegAtom, Not, Parens, ParensClose, ParensOpen};


/***** TESTS *****/
#[test]
fn test_parse_literal() {
    let input1 = Slice::with_raw_id(0, b"not foo");
    let input2 = Slice::with_raw_id(0, b"not foo()");
    let input3 = Slice::with_raw_id(0, b"not foo(bar)");
    let input4 = Slice::with_raw_id(0, b"foo");
    let input5 = Slice::with_raw_id(0, b"");

    assert_eq!(
        Literal::parse(input1),
        Ok((
            Literal::NegAtom(NegAtom {
                not_token: Not(Loc::encapsulate_range(0, ..3)),
                atom:      Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 4..7) }, args: None }),
            }),
            input1.slice(7..)
        ))
    );
    assert_eq!(
        Literal::parse(input2),
        Ok((
            Literal::NegAtom(NegAtom {
                not_token: Not(Loc::encapsulate_range(0, ..3)),
                atom:      Atom::Fact(Fact {
                    ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 4..7) },
                    args:  Some(FactArgs {
                        args: Parens {
                            open:    ParensOpen(Loc::encapsulate_range(0, 7..8)),
                            content: Punctuated::new(),
                            close:   ParensClose(Loc::encapsulate_range(0, 8..9)),
                        },
                    }),
                }),
            }),
            input2.slice(9..)
        ))
    );
    assert_eq!(
        Literal::parse(input3),
        Ok((
            Literal::NegAtom(NegAtom {
                not_token: Not(Loc::encapsulate_range(0, ..3)),
                atom:      Atom::Fact(Fact {
                    ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 4..7) },
                    args:  Some(FactArgs {
                        args: Parens {
                            open:    ParensOpen(Loc::encapsulate_range(0, 7..8)),
                            content: punct![Atom::Fact(Fact {
                                ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, 8..11) },
                                args:  None,
                            })],
                            close:   ParensClose(Loc::encapsulate_range(0, 11..12)),
                        },
                    }),
                }),
            }),
            input3.slice(12..)
        ))
    );
    assert_eq!(
        Literal::parse(input4),
        Ok((
            Literal::Atom(Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, ..3) }, args: None })),
            input4.slice(3..)
        ))
    );
    assert_eq!(
        Literal::parse(input5),
        Err(NibbleError::NotEnough(
            BranchFormatter2(
                SeqFormatter2(
                    "\"not\"",
                    BranchFormatter2(
                        SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", OptionFormatter("arguments to a fact")),
                        "a literal matching the regex \"^[A-Z][a-zA-Z0-9]+\""
                    )
                ),
                BranchFormatter2(
                    SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", OptionFormatter("arguments to a fact")),
                    "a literal matching the regex \"^[A-Z][a-zA-Z0-9]+\""
                ),
            ),
            Needed::AtLeast(1),
            Loc::encapsulate_range(0, 0..0)
        ))
    );
}

#[test]
fn test_parse_neg_atom() {
    let input1 = Slice::with_raw_id(0, b"not foo");
    let input2 = Slice::with_raw_id(0, b"not foo()");
    let input3 = Slice::with_raw_id(0, b"not foo(bar)");
    let input4 = Slice::with_raw_id(0, b"foo");
    let input5 = Slice::with_raw_id(0, b"");

    assert_eq!(
        NegAtom::parse(input1),
        Ok((
            NegAtom {
                not_token: Not(Loc::encapsulate_range(0, ..3)),
                atom:      Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 4..7) }, args: None }),
            },
            input1.slice(7..)
        ))
    );
    assert_eq!(
        NegAtom::parse(input2),
        Ok((
            NegAtom {
                not_token: Not(Loc::encapsulate_range(0, ..3)),
                atom:      Atom::Fact(Fact {
                    ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 4..7) },
                    args:  Some(FactArgs {
                        args: Parens {
                            open:    ParensOpen(Loc::encapsulate_range(0, 7..8)),
                            content: Punctuated::new(),
                            close:   ParensClose(Loc::encapsulate_range(0, 8..9)),
                        },
                    }),
                }),
            },
            input2.slice(9..)
        ))
    );
    assert_eq!(
        NegAtom::parse(input3),
        Ok((
            NegAtom {
                not_token: Not(Loc::encapsulate_range(0, ..3)),
                atom:      Atom::Fact(Fact {
                    ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 4..7) },
                    args:  Some(FactArgs {
                        args: Parens {
                            open:    ParensOpen(Loc::encapsulate_range(0, 7..8)),
                            content: punct![Atom::Fact(Fact {
                                ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, 8..11) },
                                args:  None,
                            })],
                            close:   ParensClose(Loc::encapsulate_range(0, 11..12)),
                        },
                    }),
                }),
            },
            input3.slice(12..)
        ))
    );
    assert_eq!(
        NegAtom::parse(input4),
        Err(NibbleError::Unmatched(
            SeqFormatter2(
                "\"not\"",
                BranchFormatter2(
                    SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", OptionFormatter("arguments to a fact")),
                    "a literal matching the regex \"^[A-Z][a-zA-Z0-9]+\""
                )
            ),
            Loc::encapsulate_range(0, 0..3)
        ))
    );
    assert_eq!(
        NegAtom::parse(input5),
        Err(NibbleError::NotEnough(
            SeqFormatter2(
                "\"not\"",
                BranchFormatter2(
                    SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", OptionFormatter("arguments to a fact")),
                    "a literal matching the regex \"^[A-Z][a-zA-Z0-9]+\""
                )
            ),
            Needed::Bounded(3, 3),
            Loc::encapsulate_range(0, 0..0)
        ))
    );
}
