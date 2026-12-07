//  PARSER TESTS.rs
//    by Lut99
//
//  Description:
//!   Implements unit tests for the parsers.
//

// Modules
mod atoms;
mod literals;
mod rules;
mod tokens;

// Imports
use ast_toolkit2::loc::Loc;
use ast_toolkit2::nibble::{Parsable as _, Slice};
use ast_toolkit2::punct::punct;

use crate::ast::{Arrow, Atom, Comma, Dot, Fact, Ident, Literal, Rule, RuleBody, Spec};


/***** LIBRARY *****/
#[test]
fn test_parse_spec() {
    let input1 = Slice::with_raw_id(0, b"");
    let input2 = Slice::with_raw_id(0, b"\nfoo :- bar.");
    let input3 = Slice::with_raw_id(0, b"foo :- bar. foo, bar.");
    let input4 = Slice::with_raw_id(0, b"foo :- bar. foo, bar. baz");

    assert_eq!(Spec::parse(input1), Ok((Spec { rules: Vec::new() }, input1)));
    assert_eq!(
        Spec::parse(input2),
        Ok((
            Spec {
                rules: vec![Rule {
                    consequents: punct![Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 1..4) }, args: None })],
                    tail: Some(RuleBody {
                        arrow_token: Arrow(Loc::encapsulate_range(0, 5..7)),
                        antecedents: punct![Literal::Atom(Atom::Fact(Fact {
                            ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, 8..11) },
                            args:  None,
                        }))],
                    }),
                    dot: Dot(Loc::encapsulate_range(0, 11..12)),
                }],
            },
            input2.slice(12..)
        ))
    );
    assert_eq!(
        Spec::parse(input3),
        Ok((
            Spec {
                rules: vec![
                    Rule {
                        consequents: punct![Atom::Fact(Fact {
                            ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, ..3) },
                            args:  None,
                        })],
                        tail: Some(RuleBody {
                            arrow_token: Arrow(Loc::encapsulate_range(0, 4..6)),
                            antecedents: punct![Literal::Atom(Atom::Fact(Fact {
                                ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, 7..10) },
                                args:  None,
                            }))],
                        }),
                        dot: Dot(Loc::encapsulate_range(0, 10..11)),
                    },
                    Rule {
                        consequents: punct![
                            Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 12..15) }, args: None }),
                            Comma(Loc::encapsulate_range(0, 15..16)),
                            Atom::Fact(Fact { ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, 17..20) }, args: None })
                        ],
                        tail: None,
                        dot: Dot(Loc::encapsulate_range(0, 20..21)),
                    }
                ],
            },
            input3.slice(21..)
        ))
    );
    assert_eq!(
        Spec::parse(input4),
        Ok((
            Spec {
                rules: vec![
                    Rule {
                        consequents: punct![Atom::Fact(Fact {
                            ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, ..3) },
                            args:  None,
                        })],
                        tail: Some(RuleBody {
                            arrow_token: Arrow(Loc::encapsulate_range(0, 4..6)),
                            antecedents: punct![Literal::Atom(Atom::Fact(Fact {
                                ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, 7..10) },
                                args:  None,
                            }))],
                        }),
                        dot: Dot(Loc::encapsulate_range(0, 10..11)),
                    },
                    Rule {
                        consequents: punct![
                            Atom::Fact(Fact { ident: Ident { value: "foo".into(), loc: Loc::encapsulate_range(0, 12..15) }, args: None }),
                            Comma(Loc::encapsulate_range(0, 15..16)),
                            Atom::Fact(Fact { ident: Ident { value: "bar".into(), loc: Loc::encapsulate_range(0, 17..20) }, args: None })
                        ],
                        tail: None,
                        dot: Dot(Loc::encapsulate_range(0, 20..21)),
                    }
                ],
            },
            input4.slice(21..)
        ))
    );
}
