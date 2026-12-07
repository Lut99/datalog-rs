//  ATOMS.rs
//    by Lut99
//
//  Description:
//!   Defines parser tests for datalog rules.
//

use ast_toolkit2::loc::Loc;
use ast_toolkit2::nibble::error::{Needed, NibbleError};
use ast_toolkit2::nibble::impls::option::OptionFormatter;
use ast_toolkit2::nibble::macros::seqs::*;
use ast_toolkit2::nibble::{Parsable as _, Slice};
use ast_toolkit2::punct::nibble::PunctFormatter;
use ast_toolkit2::punct::{Punctuated, punct};

use crate::ast::{Arrow, Atom, Comma, Dot, Fact, FactArgs, Ident, Literal, NegAtom, Not, Parens, ParensClose, ParensOpen, Rule, RuleBody};


/****** LIBRARY *****/
#[test]
fn test_rule() {
    let input1 = Slice::with_raw_id(0, b"a.");
    let input2 = Slice::with_raw_id(0, b"foo :- bar.");
    let input3 = Slice::with_raw_id(0, b"foo, bar.");
    let input4 = Slice::with_raw_id(0, b"bar(foo) :- baz(Qux).");
    let input5 = Slice::with_raw_id(0, b".");
    let input6 = Slice::with_raw_id(0, b":-");
    let input7 = Slice::with_raw_id(0, b"");

    assert_eq!(
        Rule::parse(input1),
        Ok((
            Rule {
                consequents: punct![Atom::Fact(Fact { ident: Ident { value: "a".into(), loc: Loc::encapsulate_range(0, ..1) }, args: None })],
                tail: None,
                dot: Dot(Loc::encapsulate_range(0, 1..2)),
            },
            input1.slice(2..)
        ))
    );
    assert_eq!(
        Rule::parse(input2),
        Ok((
            Rule {
                consequents: punct![Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, ..3) }, args: None })],
                tail: Some(RuleBody {
                    arrow_token: Arrow(Loc::encapsulate_range(0, 4..6)),
                    antecedents: punct![Literal::Atom(Atom::Fact(Fact {
                        ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, 7..10) },
                        args:  None,
                    }))],
                }),
                dot: Dot(Loc::encapsulate_range(0, 10..11)),
            },
            input2.slice(11..)
        ))
    );
    assert_eq!(
        Rule::parse(input3),
        Ok((
            Rule {
                consequents: punct![
                    Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, ..3) }, args: None }),
                    Comma(Loc::encapsulate_range(0, 3..4)),
                    Atom::Fact(Fact { ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, 5..8) }, args: None })
                ],
                tail: None,
                dot: Dot(Loc::encapsulate_range(0, 8..9)),
            },
            input3.slice(9..)
        ))
    );
    assert_eq!(
        Rule::parse(input4),
        Ok((
            Rule {
                consequents: punct![Atom::Fact(Fact {
                    ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, ..3) },
                    args:  Some(FactArgs {
                        args: Parens {
                            open:    ParensOpen(Loc::encapsulate_range(0, 3..4)),
                            content: punct![Atom::Fact(Fact {
                                ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 4..7) },
                                args:  None,
                            })],
                            close:   ParensClose(Loc::encapsulate_range(0, 7..8)),
                        },
                    }),
                })],
                tail: Some(RuleBody {
                    arrow_token: Arrow(Loc::encapsulate_range(0, 9..11)),
                    antecedents: punct![Literal::Atom(Atom::Fact(Fact {
                        ident: Ident { value: "baz".into(), loc: Loc::encapsulate_range(0, 12..15) },
                        args:  Some(FactArgs {
                            args: Parens {
                                open:    ParensOpen(Loc::encapsulate_range(0, 15..16)),
                                content: punct![Atom::Var(Ident { value: "Qux".into(), loc: Loc::encapsulate_range(0, 16..19) })],
                                close:   ParensClose(Loc::encapsulate_range(0, 19..20)),
                            },
                        }),
                    }))],
                }),
                dot: Dot(Loc::encapsulate_range(0, 20..21)),
            },
            input4.slice(21..)
        ))
    );
    assert_eq!(
        Rule::parse(input5),
        Ok((Rule { consequents: Punctuated::new(), tail: None, dot: Dot(Loc::encapsulate_range(0, ..1)) }, input5.slice(1..)))
    );
    assert_eq!(
        Rule::parse(input6),
        Err(NibbleError::NotEnough(
            SeqFormatter3(
                PunctFormatter(
                    BranchFormatter2(
                        SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]*\"", OptionFormatter("arguments to a fact")),
                        "a literal matching the regex \"^[A-Z][a-zA-Z0-9]*\""
                    ),
                    "\",\""
                ),
                OptionFormatter(SeqFormatter2(
                    "\":-\"",
                    PunctFormatter(
                        BranchFormatter2(
                            SeqFormatter2(
                                "\"not\"",
                                BranchFormatter2(
                                    SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]*\"", OptionFormatter("arguments to a fact")),
                                    "a literal matching the regex \"^[A-Z][a-zA-Z0-9]*\""
                                )
                            ),
                            BranchFormatter2(
                                SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]*\"", OptionFormatter("arguments to a fact")),
                                "a literal matching the regex \"^[A-Z][a-zA-Z0-9]*\""
                            )
                        ),
                        "\",\""
                    )
                )),
                "\".\""
            ),
            Needed::Bounded(1, 1),
            Loc::encapsulate_range(0, 2..2)
        ))
    );
    assert_eq!(
        Rule::parse(input7),
        Err(NibbleError::NotEnough(
            SeqFormatter3(
                PunctFormatter(
                    BranchFormatter2(
                        SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]*\"", OptionFormatter("arguments to a fact")),
                        "a literal matching the regex \"^[A-Z][a-zA-Z0-9]*\""
                    ),
                    "\",\""
                ),
                OptionFormatter(SeqFormatter2(
                    "\":-\"",
                    PunctFormatter(
                        BranchFormatter2(
                            SeqFormatter2(
                                "\"not\"",
                                BranchFormatter2(
                                    SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]*\"", OptionFormatter("arguments to a fact")),
                                    "a literal matching the regex \"^[A-Z][a-zA-Z0-9]*\""
                                )
                            ),
                            BranchFormatter2(
                                SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]*\"", OptionFormatter("arguments to a fact")),
                                "a literal matching the regex \"^[A-Z][a-zA-Z0-9]*\""
                            )
                        ),
                        "\",\""
                    )
                )),
                "\".\""
            ),
            Needed::Bounded(1, 1),
            Loc::encapsulate_range(0, 0..0)
        ))
    );
}

#[test]
fn test_rule_body() {
    let input1 = Slice::with_raw_id(0, b":- foo");
    let input2 = Slice::with_raw_id(0, b":- not foo(), bar(baz)");
    let input3 = Slice::with_raw_id(0, b"foo");
    let input4 = Slice::with_raw_id(0, b":-");
    let input5 = Slice::with_raw_id(0, b"");

    assert_eq!(
        RuleBody::parse(input1),
        Ok((
            RuleBody {
                arrow_token: Arrow(Loc::encapsulate_range(0, ..2)),
                antecedents: punct![Literal::Atom(Atom::Fact(Fact {
                    ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 3..6) },
                    args:  None,
                }))],
            },
            input1.slice(6..)
        ))
    );
    assert_eq!(
        RuleBody::parse(input2),
        Ok((
            RuleBody {
                arrow_token: Arrow(Loc::encapsulate_range(0, ..2)),
                antecedents: punct![
                    Literal::NegAtom(NegAtom {
                        not_token: Not(Loc::encapsulate_range(0, 3..6)),
                        atom:      Atom::Fact(Fact {
                            ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 7..10) },
                            args:  Some(FactArgs {
                                args: Parens {
                                    open:    ParensOpen(Loc::encapsulate_range(0, 10..11)),
                                    content: Punctuated::new(),
                                    close:   ParensClose(Loc::encapsulate_range(0, 11..12)),
                                },
                            }),
                        }),
                    }),
                    Comma(Loc::encapsulate_range(0, 12..13)),
                    Literal::Atom(Atom::Fact(Fact {
                        ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, 14..17) },
                        args:  Some(FactArgs {
                            args: Parens {
                                open:    ParensOpen(Loc::encapsulate_range(0, 17..18)),
                                content: punct![Atom::Fact(Fact {
                                    ident: Ident { value: "baz".into(), loc: Loc::encapsulate_range(0, 18..21) },
                                    args:  None,
                                })],
                                close:   ParensClose(Loc::encapsulate_range(0, 21..22)),
                            },
                        }),
                    }))
                ],
            },
            input2.slice(22..)
        ))
    );
    assert_eq!(
        RuleBody::parse(input3),
        Err(NibbleError::Unmatched(
            SeqFormatter2(
                "\":-\"",
                PunctFormatter(
                    BranchFormatter2(
                        SeqFormatter2(
                            "\"not\"",
                            BranchFormatter2(
                                SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]*\"", OptionFormatter("arguments to a fact")),
                                "a literal matching the regex \"^[A-Z][a-zA-Z0-9]*\""
                            )
                        ),
                        BranchFormatter2(
                            SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]*\"", OptionFormatter("arguments to a fact")),
                            "a literal matching the regex \"^[A-Z][a-zA-Z0-9]*\""
                        )
                    ),
                    "\",\""
                )
            ),
            Loc::encapsulate_range(0, ..2)
        ))
    );
    assert_eq!(
        RuleBody::parse(input4),
        Ok((RuleBody { arrow_token: Arrow(Loc::encapsulate_range(0, ..2)), antecedents: Punctuated::new() }, input4.slice(2..)))
    );
    assert_eq!(
        RuleBody::parse(input5),
        Err(NibbleError::NotEnough(
            SeqFormatter2(
                "\":-\"",
                PunctFormatter(
                    BranchFormatter2(
                        SeqFormatter2(
                            "\"not\"",
                            BranchFormatter2(
                                SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]*\"", OptionFormatter("arguments to a fact")),
                                "a literal matching the regex \"^[A-Z][a-zA-Z0-9]*\""
                            )
                        ),
                        BranchFormatter2(
                            SeqFormatter2("a literal matching the regex \"^[a-z][a-zA-Z0-9]*\"", OptionFormatter("arguments to a fact")),
                            "a literal matching the regex \"^[A-Z][a-zA-Z0-9]*\""
                        )
                    ),
                    "\",\""
                )
            ),
            Needed::Bounded(2, 2),
            Loc::encapsulate_range(0, 0..0)
        ))
    );
}
