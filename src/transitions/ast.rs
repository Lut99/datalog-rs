//  AST.rs
//    by Lut99
//
//  Created:
//    28 Nov 2024, 10:50:29
//  Last edited:
//    11 Feb 2025, 17:58:09
//  Auto updated?
//    Yes
//
//  Description:
//!   Defines an AST that is a strict superset of the datalog one.
//

use std::fmt::{Display, Formatter, Result as FResult};
use std::ops::{Deref, DerefMut};

use ast_toolkit2::loc::{Loc, Located};
use ast_toolkit2::nibble::Parsable;
use ast_toolkit2::punct::Punctuated;
use ast_toolkit2::tree::Node;
use ast_toolkit2::visit::{Visit, VisitMut};

use crate::ast::{Atom, Comma, Dot, Ident, Literal, Rule, RuleBody};
use crate::ir;


/***** TOPLEVEL *****/
/// The root node that specifies a policy.
///
/// # Syntax
/// ```plain
/// foo :- bar, baz(quz).
/// foo.
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub struct TransitionSpec {
    /// The list of phrases (rules|transitions) in this program.
    pub phrases: Vec<Phrase>,
}
impl Display for TransitionSpec {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        for phrase in &self.phrases {
            phrase.fmt(f)?;
            writeln!(f)?;
        }
        Ok(())
    }
}

/// Specifies a single phrase.
///
/// # Syntax
/// ```plain
/// #foo {
///     +{ foo }.
///     ~{ bar } :- baz(quz).
/// }.
/// !{ #foo }.
/// foo :- bar, baz(quz).
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
pub enum Phrase {
    /// It's a postulation of zero or more rules.
    Postulation(Postulation),
    /// It's a plain rule.
    Rule(Rule),
    /// It's the definition of a transition.
    Transition(Transition),
    /// It's the trigger of zero or more transitions.
    Trigger(Trigger),
}
impl Display for Phrase {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        match self {
            Self::Postulation(p) => p.fmt(f),
            Self::Rule(r) => r.fmt(f),
            Self::Transition(t) => t.fmt(f),
            Self::Trigger(t) => t.fmt(f),
        }
    }
}



/// Specifies a postulation of some kind.
///
/// # Syntax
/// ```plain
/// +{ foo }.
/// ~{ bar } :- baz(quz).
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub struct Postulation {
    /// The operator.
    pub op: PostulationOp,
    /// The fact(s) postulated.
    pub consequents: Curly<Punctuated<Atom, Comma>>,
    /// The tail of the postulation.
    pub tail: Option<RuleBody>,
    /// The dot token at the end.
    pub dot: Dot,
}
impl Postulation {
    /// Gets the postulation as a regular rule.
    ///
    /// This is powerful for reasoning, where the postconditions are computed on whether the
    /// preconditions hold in the current state.
    ///
    /// # Returns
    /// A [`Rule`] that can be used to find out if the post conditions hold.
    pub fn to_rule(&self) -> ir::Rule<ir::Atom> {
        ir::Rule {
            consequents:     self.consequents.content.values().map(Atom::compile).collect(),
            pos_antecedents: self
                .tail
                .iter()
                .flat_map(|t| t.antecedents.values().filter(|l| l.is_positive()).map(Literal::atom))
                .map(Atom::compile)
                .collect(),
            neg_antecedents: self
                .tail
                .iter()
                .flat_map(|t| t.antecedents.values().filter(|l| !l.is_positive()).map(Literal::atom))
                .map(Atom::compile)
                .collect(),
        }
    }
}
impl Display for Postulation {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        write!(f, "{}{{", self.op)?;
        if !self.consequents.content.is_empty() {
            write!(f, " ")?;
            for (i, atom) in self.consequents.content.values().enumerate() {
                if i > 0 {
                    write!(f, ",")?;
                    if f.alternate() {
                        write!(f, " ")?;
                    }
                }
                atom.fmt(f)?;
            }
            write!(f, " ")?;
        }
        write!(f, "}}")?;
        if let Some(tail) = &self.tail {
            tail.fmt(f)?;
        }
        write!(f, ".")
    }
}

/// Specifies the possible postulation types.
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
pub enum PostulationOp {
    /// Creates facts.
    Create(Add),
    /// Hides previously created facts.
    Obfuscate(Squiggly),
}
impl Display for PostulationOp {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        match self {
            Self::Create(_) => write!(f, "+"),
            Self::Obfuscate(_) => write!(f, "-"),
        }
    }
}



/// Specifies the definition of a transition.
///
/// # Syntax
/// ```plain
/// #foo {
///     +{ foo }.
///     ~{ bar } :- baz(quz).
/// }.
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub struct Transition {
    /// The identifier of the transition.
    #[cfg_attr(feature = "parser", parse(as = TransIdent))]
    pub ident: Ident,
    /// The posulations nested inside.
    pub postulations: Curly<Vec<Postulation>>,
    /// The dot token at the end.
    pub dot: Dot,
}
impl Display for Transition {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        write!(f, "{} {{", self.ident)?;
        if f.alternate() && !self.postulations.content.is_empty() {
            writeln!(f)?;
        }
        for post in self.postulations.content.iter() {
            write!(f, " ")?;
            if f.alternate() {
                write!(f, "   ")?;
            }
            post.fmt(f)?;
            if f.alternate() {
                writeln!(f)?;
            }
        }
        if !f.alternate() {
            write!(f, " ")?;
        }
        write!(f, "}}")
    }
}



/// Specifies the triggering of a transition.
///
/// # Syntax
/// ```plain
/// !{ #foo }.
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub struct Trigger {
    /// The exclamation mark.
    pub exclaim_token: Exclaim,
    /// The list of transition identifiers triggered.
    #[cfg_attr(feature = "parser", parse(as = Curly<Vec<TransIdent>>))]
    pub idents: Curly<Vec<Ident>>,
    /// The dot token at the end.
    pub dot: Dot,
}
impl Display for Trigger {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        write!(f, "!{{")?;
        if f.alternate() && !self.idents.content.is_empty() {
            writeln!(f)?;
        }
        for ident in &self.idents.content {
            write!(f, " ")?;
            if f.alternate() {
                write!(f, "   ")?;
            }
            ident.fmt(f)?;
        }
        if !f.alternate() {
            write!(f, " ")?;
        }
        write!(f, "}}")
    }
}



/// Represents phase identifiers.
///
/// Does not actually occur in the AST but rather is used to parse identifiers as if they are
/// transition identifiers.
///
/// # Syntax
/// ```plain
/// Foo
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, PartialOrd, Ord)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace = r"^(\s|//[^\n]*\n)+"))]
#[node(lit = "^#[a-zA-Z0-9_]*")]
pub struct TransIdent {
    pub value: String,
    pub loc:   Loc,
}
impl From<TransIdent> for Ident {
    #[inline(always)]
    fn from(TransIdent { value, loc }: TransIdent) -> Self { Self { value, loc } }
}





/***** TOKENS *****/
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace = r"^(\s|//[^\n]*\n)+"))]
#[node(term = "+")]
pub struct Add(pub Loc);
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace = r"^(\s|//[^\n]*\n)+"))]
#[node(term = "~")]
pub struct Squiggly(pub Loc);
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace = r"^(\s|//[^\n]*\n)+"))]
#[node(term = "!")]
pub struct Exclaim(pub Loc);

#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub struct Curly<T> {
    pub open:    CurlyOpen,
    pub content: T,
    pub close:   CurlyClose,
}
impl<T> Deref for Curly<T> {
    type Target = T;

    #[inline(always)]
    fn deref(&self) -> &Self::Target { &self.content }
}
impl<T> DerefMut for Curly<T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.content }
}
impl From<Curly<Vec<TransIdent>>> for Curly<Vec<Ident>> {
    #[inline]
    fn from(Curly { open, content, close }: Curly<Vec<TransIdent>>) -> Self {
        Self { open, content: content.into_iter().map(Ident::from).collect(), close }
    }
}
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace = r"^(\s|//[^\n]*\n)+"))]
#[node(term = "{")]
pub struct CurlyOpen(pub Loc);
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace = r"^(\s|//[^\n]*\n)+"))]
#[node(term = "}")]
pub struct CurlyClose(pub Loc);
