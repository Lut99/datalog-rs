//  ATOMS.rs
//    by Lut99
//
//  Description:
//!   Defines parser tests for datalog atoms.
//

use std::convert::Infallible;

use ast_toolkit2::loc::Loc;
use ast_toolkit2::nibble::error::{Needed, NibbleError};
use ast_toolkit2::nibble::impls::option::OptionFormatter;
use ast_toolkit2::nibble::macros::seqs::*;
use ast_toolkit2::nibble::macros::{CutError, DynError};
use ast_toolkit2::nibble::{Parsable as _, Slice};
use ast_toolkit2::punct::{Punctuated, punct};

use crate::ast::{Atom, Comma, Fact, FactArgs, Ident, Parens, ParensClose, ParensOpen, Var};


/***** TESTS *****/
#[test]
fn test_parse_atom() {
    let input1 = Slice::with_raw_id(0, b"qux()");
    let input2 = Slice::with_raw_id(0, b"qux(foo)");
    let input3 = Slice::with_raw_id(0, b"qux(Bar, baz)");
    let input4 = Slice::with_raw_id(0, b"foo");
    let input5 = Slice::with_raw_id(0, b"(foo bar)");
    let input6 = Slice::with_raw_id(0, b"foo(#)");
    let input7 = Slice::with_raw_id(0, b"Bar");
    let input8 = Slice::with_raw_id(0, b"");

    assert_eq!(
        Atom::parse(input1),
        Ok((
            Atom::Fact(Fact {
                ident: Ident { value: "qux".into(), loc: Loc::encapsulate_range(0, ..3) },
                args:  Some(FactArgs {
                    args: Parens {
                        open:    ParensOpen(Loc::encapsulate_range(0, 3..4)),
                        content: Punctuated::new(),
                        close:   ParensClose(Loc::encapsulate_range(0, 4..5)),
                    },
                }),
            }),
            input1.slice(5..)
        ))
    );
    assert_eq!(
        Atom::parse(input2),
        Ok((
            Atom::Fact(Fact {
                ident: Ident { value: "qux".into(), loc: Loc::encapsulate_range(0, ..3) },
                args:  Some(FactArgs {
                    args: Parens {
                        open:    ParensOpen(Loc::encapsulate_range(0, 3..4)),
                        content: punct![Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 5..7) }, args: None })],
                        close:   ParensClose(Loc::encapsulate_range(0, 7..8)),
                    },
                }),
            }),
            input2.slice(8..)
        ))
    );
    assert_eq!(
        Atom::parse(input3),
        Ok((
            Atom::Fact(Fact {
                ident: Ident { value: "qux".into(), loc: Loc::encapsulate_range(0, ..3) },
                args:  Some(FactArgs {
                    args: Parens {
                        open:    ParensOpen(Loc::encapsulate_range(0, 3..4)),
                        content: punct![
                            Atom::Var(Ident { value: "Bar".into(), loc: Loc::encapsulate_range(0, 5..7) }),
                            Comma(Loc::encapsulate_range(0, 7..8)),
                            Atom::Fact(Fact { ident: Ident { value: "baz".into(), loc: Loc::encapsulate_range(0, 9..12) }, args: None })
                        ],
                        close:   ParensClose(Loc::encapsulate_range(0, 12..13)),
                    },
                }),
            }),
            input3.slice(13..)
        ))
    );
    assert_eq!(
        Atom::parse(input4),
        Ok((Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, ..3) }, args: None }), input4.slice(3..)))
    );
    assert_eq!(
        Atom::parse(input5),
        Err(NibbleError::Unmatched(
            BranchFormatter2(
                SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", OptionFormatter("arguments to a fact")),
                "a literal matching the regex \"^[A-Z][a-zA-Z0-9]+\""
            ),
            Loc::encapsulate_range(0, ..0)
        ))
    );
    assert_eq!(
        Atom::parse(input6),
        Err(NibbleError::Error(Error2::Parser1(Error2::Parser2(DynError(Box::new(Error3::<Infallible, Infallible, _>::Parser3(CutError(
            NibbleError::<_, Infallible>::Unmatched("\")\"", Loc::encapsulate_range(0, 4..5))
        ))))))))
    );
    assert_eq!(Atom::parse(input7), Ok((Atom::Var(Ident { value: "Bar".into(), loc: Loc::encapsulate_range(0, ..3) }), input7.slice(3..))));
    assert_eq!(
        Atom::parse(input8),
        Err(NibbleError::NotEnough(
            BranchFormatter2(
                SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", OptionFormatter("arguments to a fact")),
                "a literal matching the regex \"^[A-Z][a-zA-Z0-9]+\""
            ),
            Needed::AtLeast(1),
            Loc::encapsulate_range(0, 0..0)
        ))
    );
}

#[test]
fn test_parse_fact() {
    let input1 = Slice::with_raw_id(0, b"qux()");
    let input2 = Slice::with_raw_id(0, b"qux(foo)");
    let input3 = Slice::with_raw_id(0, b"qux(Bar, baz)");
    let input4 = Slice::with_raw_id(0, b"foo");
    let input5 = Slice::with_raw_id(0, b"(foo bar)");
    let input6 = Slice::with_raw_id(0, b"foo(#)");
    let input7 = Slice::with_raw_id(0, b"Bar");
    let input8 = Slice::with_raw_id(0, b"");

    assert_eq!(
        Fact::parse(input1),
        Ok((
            Fact {
                ident: Ident { value: "qux".into(), loc: Loc::encapsulate_range(0, ..3) },
                args:  Some(FactArgs {
                    args: Parens {
                        open:    ParensOpen(Loc::encapsulate_range(0, 3..4)),
                        content: Punctuated::new(),
                        close:   ParensClose(Loc::encapsulate_range(0, 4..5)),
                    },
                }),
            },
            input1.slice(5..)
        ))
    );
    assert_eq!(
        Fact::parse(input2),
        Ok((
            Fact {
                ident: Ident { value: "qux".into(), loc: Loc::encapsulate_range(0, ..3) },
                args:  Some(FactArgs {
                    args: Parens {
                        open:    ParensOpen(Loc::encapsulate_range(0, 3..4)),
                        content: punct![Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 5..7) }, args: None })],
                        close:   ParensClose(Loc::encapsulate_range(0, 7..8)),
                    },
                }),
            },
            input2.slice(8..)
        ))
    );
    assert_eq!(
        Fact::parse(input3),
        Ok((
            Fact {
                ident: Ident { value: "qux".into(), loc: Loc::encapsulate_range(0, ..3) },
                args:  Some(FactArgs {
                    args: Parens {
                        open:    ParensOpen(Loc::encapsulate_range(0, 3..4)),
                        content: punct![
                            Atom::Var(Ident { value: "Bar".into(), loc: Loc::encapsulate_range(0, 5..7) }),
                            Comma(Loc::encapsulate_range(0, 7..8)),
                            Atom::Fact(Fact { ident: Ident { value: "baz".into(), loc: Loc::encapsulate_range(0, 9..12) }, args: None })
                        ],
                        close:   ParensClose(Loc::encapsulate_range(0, 12..13)),
                    },
                }),
            },
            input3.slice(13..)
        ))
    );
    assert_eq!(
        Fact::parse(input4),
        Ok((Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, ..3) }, args: None }, input4.slice(3..)))
    );
    assert_eq!(
        Fact::parse(input5),
        Err(NibbleError::Unmatched(
            SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", OptionFormatter("arguments to a fact")),
            Loc::encapsulate_range(0, ..0)
        ))
    );
    assert_eq!(
        Fact::parse(input6),
        Err(NibbleError::Error(Error2::Parser2(DynError(Box::new(Error3::<Infallible, Infallible, _>::Parser3(CutError(NibbleError::<
            _,
            Infallible,
        >::Unmatched(
            "\")\"",
            Loc::encapsulate_range(0, 4..5)
        ))))))))
    );
    assert_eq!(
        Fact::parse(input7),
        Err(NibbleError::Unmatched(
            SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", OptionFormatter("arguments to a fact")),
            Loc::encapsulate_range(0, 0..0)
        ))
    );
    assert_eq!(
        Fact::parse(input8),
        Err(NibbleError::NotEnough(
            SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]+\"", OptionFormatter("arguments to a fact")),
            Needed::AtLeast(1),
            Loc::encapsulate_range(0, 0..0)
        ))
    );
}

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
        FactArgs::parse(input1),
        Ok((
            FactArgs {
                args: Parens {
                    open:    ParensOpen(Loc::encapsulate_range(0, ..1)),
                    content: Punctuated::new(),
                    close:   ParensClose(Loc::encapsulate_range(0, 1..2)),
                },
            },
            input1.slice(2..)
        ))
    );
    assert_eq!(
        FactArgs::parse(input2),
        Ok((
            FactArgs {
                args: Parens {
                    open:    ParensOpen(Loc::encapsulate_range(0, ..1)),
                    content: punct![Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 1..4) }, args: None })],
                    close:   ParensClose(Loc::encapsulate_range(0, 4..5)),
                },
            },
            input2.slice(5..)
        ))
    );
    assert_eq!(
        FactArgs::parse(input3),
        Ok((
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
        ))
    );
    assert_eq!(FactArgs::parse(input4), Err(NibbleError::Unmatched("arguments to a fact", Loc::encapsulate_range(0, ..1))));
    assert_eq!(
        FactArgs::parse(input5),
        Err(NibbleError::Error(DynError(Box::new(Error3::<Infallible, Infallible, _>::Parser3(CutError(NibbleError::<_, Infallible>::Unmatched(
            "\")\"",
            Loc::encapsulate_range(0, 5..6)
        )))))))
    );
    assert_eq!(
        FactArgs::parse(input6),
        Err(NibbleError::Error(DynError(Box::new(Error3::<Infallible, Infallible, _>::Parser3(CutError(NibbleError::<_, Infallible>::Unmatched(
            "\")\"",
            Loc::encapsulate_range(0, 1..2)
        )))))))
    );
    assert_eq!(FactArgs::parse(input7), Err(NibbleError::NotEnough("arguments to a fact", Needed::Bounded(1, 1), Loc::encapsulate_range(0, ()))));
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
