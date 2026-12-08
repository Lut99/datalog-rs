//  MOD.rs
//    by Lut99
//
//  Created:
//    13 Mar 2024, 16:43:37
//  Last edited:
//    13 Feb 2025, 16:54:35
//  Auto updated?
//    Yes
//
//  Description:
//!   Defines the datalog-with-negation AST.
//

// Imports
use std::error::Error;
use std::fmt::{Display, Formatter, Result as FResult};
use std::ops::{Deref, DerefMut};

use ast_toolkit2::diag::Diagnostic;
pub use ast_toolkit2::loc::Loc;
use ast_toolkit2::loc::Located;
#[cfg(feature = "parser")]
use ast_toolkit2::nibble::Parsable;
pub use ast_toolkit2::punct::Punctuated;
#[cfg(feature = "macros")]
pub use ast_toolkit2::punct::punct;
use ast_toolkit2::tree::Node;
use ast_toolkit2::visit::{Visit, VisitMut};
// Re-export the derive macro
#[cfg(feature = "macros")]
pub use datalog_macros::datalog;


/***** ERRORS *****/
/// Generic syntax error for when we just failed to parse.
#[derive(Debug, Diagnostic, Eq, PartialEq)]
#[diag(error, loc)]
pub struct SyntaxError(pub Loc);
impl Display for SyntaxError {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult { write!(f, "Syntax error") }
}
impl Error for SyntaxError {}





/***** LIBRARY *****/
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
pub struct Spec {
    /// The list of rules in this program.
    pub rules: Vec<Rule>,
}
impl Display for Spec {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        for rule in &self.rules {
            rule.fmt(f)?;
            writeln!(f)?;
        }
        Ok(())
    }
}



/// Specifies a single rule.
///
/// # Syntax
/// ```plain
/// foo :- bar, baz(quz).
/// foo.
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub struct Rule {
    /// A list of consequents (i.e., instances produced by this rule).
    pub consequents: Punctuated<Atom, Comma>,
    /// An optional second part that describes the antecedents.
    pub tail: Option<RuleBody>,
    /// The closing dot after each rule.
    pub dot: Dot,
}
impl Rule {
    /// Returns an iterator over the atoms in the rule's consequents and antecedents, if any.
    ///
    /// # Returns
    /// An [`Iterator`] yielding zero or more atoms.
    #[inline]
    pub fn atoms(&self) -> impl Iterator<Item = &Atom> { self.consequents.values().chain(self.tail.iter().flat_map(RuleBody::atoms)) }

    /// Returns an iterator over the atoms in the rule's consequents and antecedents, if any.
    ///
    /// # Returns
    /// An [`Iterator`] yielding zero or more mutable references to atoms.
    #[inline]
    pub fn atoms_mut(&mut self) -> impl Iterator<Item = &mut Atom> {
        self.consequents.values_mut().chain(self.tail.iter_mut().flat_map(RuleBody::atoms_mut))
    }

    /// Returns an iterator over the atoms in the rule's antecedents, if any.
    ///
    /// # Returns
    /// An [`Iterator`] yielding zero or more antecedents.
    #[inline]
    pub fn antecedents(&self) -> impl Iterator<Item = &Literal> { self.tail.iter().flat_map(|t| t.antecedents.values()) }

    /// Returns an iterator over the atoms in the rule's antecedents, if any.
    ///
    /// # Returns
    /// An [`Iterator`] yielding zero or more mutable references to antecedents.
    #[inline]
    pub fn antecedents_mut(&mut self) -> impl Iterator<Item = &mut Literal> { self.tail.iter_mut().flat_map(|t| t.antecedents.values_mut()) }
}
impl Display for Rule {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        for (i, atom) in self.consequents.values().enumerate() {
            if i > 0 {
                write!(f, ",")?;
                if f.alternate() {
                    write!(f, " ")?;
                }
            }
            atom.fmt(f)?;
        }
        if let Some(tail) = &self.tail {
            tail.fmt(f)?;
        }
        Ok(())
    }
}

/// Defines the second half of the rule, if any.
///
/// # Syntax
/// ```plain
/// :- foo, bar(baz)
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub struct RuleBody {
    /// The arrow token.
    pub arrow_token: Arrow,
    /// The list of antecedents.
    pub antecedents: Punctuated<Literal, Comma>,
}
impl RuleBody {
    /// Returns an iterator over the atoms in the rule's antecedents, if any.
    ///
    /// # Returns
    /// An [`Iterator`] yielding zero or more antecedents.
    #[inline]
    pub fn atoms(&self) -> impl Iterator<Item = &Atom> { self.antecedents.values().map(Literal::atom) }

    /// Returns an iterator over the atoms in the rule's antecedents, if any.
    ///
    /// # Returns
    /// An [`Iterator`] yielding zero or more mutable references to antecedents.
    #[inline]
    pub fn atoms_mut(&mut self) -> impl Iterator<Item = &mut Atom> { self.antecedents.values_mut().map(Literal::atom_mut) }
}
impl Display for RuleBody {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        write!(f, " :- ")?;
        for (i, lit) in self.antecedents.values().enumerate() {
            if i > 0 {
                write!(f, ",")?;
                if f.alternate() {
                    write!(f, " ")?;
                }
            }
            lit.fmt(f)?;
        }
        Ok(())
    }
}



/// Represents a single antecedent, as it were.
///
/// # Syntax
/// ```plain
/// foo
/// foo(bar)
/// not foo
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub enum Literal {
    /// Negated atom.
    ///
    /// # Syntax
    /// ```plain
    /// not foo
    /// ```
    // NOTE: MUST BE BEFORE ATOM OR ELSE PARSE ORDER SHITS ITSELF
    NegAtom(NegAtom),
    /// Non-negated atom.
    ///
    /// # Syntax
    /// ```plain
    /// foo
    /// foo(bar)
    /// ```
    Atom(Atom),
}
impl Literal {
    /// Returns the polarity of the literal.
    ///
    /// # Returns
    /// True if this is a positive literal ([`Literal::Atom`]), or false if it's a negative literal ([`Literal::NegAtom`]).
    pub fn is_positive(&self) -> bool { matches!(self, Self::Atom(_)) }

    /// Returns the atom that appears in all variants of the literal.
    ///
    /// # Returns
    /// A reference to the [`Atom`] contained within.
    pub fn atom(&self) -> &Atom {
        match self {
            Self::Atom(a) => a,
            Self::NegAtom(na) => &na.atom,
        }
    }

    /// Returns the atom that appears in all variants of the literal.
    ///
    /// # Returns
    /// A mutable reference to the [`Atom`] contained within.
    pub fn atom_mut(&mut self) -> &mut Atom {
        match self {
            Self::Atom(a) => a,
            Self::NegAtom(na) => &mut na.atom,
        }
    }

    /// Returns if there are any variables in the nested atom.
    ///
    /// # Returns
    /// False if there is at least one [`Atom::Var`] recursively, or true otherwise.
    #[inline]
    pub fn is_grounded(&self) -> bool { self.atom().is_grounded() }
}
impl Display for Literal {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        match self {
            Self::Atom(a) => a.fmt(f),
            Self::NegAtom(na) => na.fmt(f),
        }
    }
}

/// Wraps around an [`Atom`] to express its non-existance.
///
/// # Syntax
/// ```plain
/// not foo
/// not foo(bar)
/// ```
#[derive(Clone, Debug, Eq, Hash, Node, Located, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub struct NegAtom {
    /// The not-token.
    pub not_token: Not,
    /// The atom that was negated.
    #[cfg_attr(feature = "parser", parse(cut))]
    pub atom:      Atom,
}
impl Display for NegAtom {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        write!(f, "not ")?;
        self.atom.fmt(f)
    }
}



/// Defines a constructor application of facts _or_ a variable.
///
/// # Syntax
/// ```plain
/// foo
/// foo(bar, Baz)
/// Bar
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
pub enum Atom {
    /// It's a Fact.
    ///
    /// # Syntax
    /// ```plain
    /// foo
    /// foo(bar, Baz)
    /// ```
    Fact(Fact),
    /// It's a variable.
    ///
    /// # Syntax
    /// ```plain
    /// Bar
    /// ```
    Var(#[cfg_attr(feature = "parser", parse(as = Var))] Ident),
}
impl Atom {
    /// Returns whether this atom has any arguments.
    ///
    /// If true, implies [`Atom::is_grounded`] will also return true.
    ///
    /// # Returns
    /// False if it has, true if it hasn't.
    #[inline]
    pub fn is_constant(&self) -> bool {
        match self {
            Self::Fact(f) => f.is_constant(),
            Self::Var(_) => false,
        }
    }

    /// Returns an iterator over the internal arguments.
    ///
    /// # Returns
    /// Some [`Iterator`] over [`Atom`] (references).
    #[inline]
    pub fn args(&self) -> impl Iterator<Item = &Self> {
        match self {
            Self::Fact(f) => Some(f.args.iter().flat_map(|t| t.args.content.values())).into_iter().flatten(),
            Self::Var(_) => None.into_iter().flatten(),
        }
    }

    /// Returns an iterator over the internal arguments.
    ///
    /// # Returns
    /// Some [`Iterator`] over [`Atom`] (mutable references).
    #[inline]
    pub fn args_mut(&mut self) -> impl Iterator<Item = &mut Self> {
        match self {
            Self::Fact(f) => Some(f.args.iter_mut().flat_map(|t| t.args.content.values_mut())).into_iter().flatten(),
            Self::Var(_) => None.into_iter().flatten(),
        }
    }

    /// Returns whether this atom is a variable
    ///
    /// Note that this is different from [`Atom::is_grounded()`]. That one checks if THIS atom
    /// _or_, if not_ any ARGUMENTS are variables recursively; this function checks only if THIS
    /// atom is a variable.
    ///
    /// # Returns
    /// True if this is an [`Atom::Var`], or else false.
    #[inline]
    pub const fn is_var(&self) -> bool { matches!(self, Self::Var(_)) }

    /// Returns whether this atom has any variables.
    ///
    /// Note that this is different from [`Atom::is_var()`]. That one checks if THIS atom is a
    /// variable; this function checks if THIS atom _or_, if not, any ARGUMENTS are variables
    /// recursively.
    ///
    /// # Returns
    /// False if it has, true if it hasn't.
    #[inline]
    pub fn is_grounded(&self) -> bool {
        match self {
            Self::Fact(f) => f.is_grounded(),
            Self::Var(_) => false,
        }
    }

    /// Returns an iterator over the internal variables.
    ///
    /// # Returns
    /// Some [`Iterator`] over [`Ident`] (references).
    #[inline]
    pub fn vars(&self) -> impl Iterator<Item = &Ident> {
        match self {
            Self::Fact(f) => Box::new(f.vars()) as Box<dyn Iterator<Item = &Ident>>,
            Self::Var(v) => Box::new(Some(v).into_iter()),
        }
    }

    /// Returns an iterator over the internal variables.
    ///
    /// # Returns
    /// Some [`Iterator`] over [`Ident`] (mutable references).
    #[inline]
    pub fn vars_mut(&mut self) -> impl Iterator<Item = &mut Ident> {
        match self {
            Self::Fact(f) => Box::new(f.vars_mut()) as Box<dyn Iterator<Item = &mut Ident>>,
            Self::Var(v) => Box::new(Some(v).into_iter()),
        }
    }
}
impl Display for Atom {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        match self {
            Self::Fact(fa) => fa.fmt(f),
            Self::Var(v) => v.fmt(f),
        }
    }
}

/// Defines a fact, which is an identifier followed by zero or more arguments.
///
/// Kinda like a function application. Can be recursive.
///
/// # Syntax
/// ```plain
/// foo
/// foo(bar, Baz)
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub struct Fact {
    /// The identifier itself.
    pub ident: Ident,
    /// Any arguments.
    pub args:  Option<FactArgs>,
}
impl Fact {
    /// Returns whether this atom has any arguments.
    ///
    /// If true, implies [`Fact::is_grounded`] will also return true.
    ///
    /// # Returns
    /// False if it has, true if it hasn't.
    #[inline]
    pub fn is_constant(&self) -> bool { self.args.as_ref().map(|a| a.args.content.is_empty()).unwrap_or(true) }

    /// Returns an iterator over the arguments in this fact, if any.
    ///
    /// # Returns
    /// An [`Iterator`] yielding zero or more [`Atom`]s representing each argument.
    #[inline]
    pub fn args(&self) -> impl Iterator<Item = &Atom> { self.args.iter().flat_map(|t| t.args.content.values()).into_iter() }

    /// Returns an iterator over the arguments in this fact, if any.
    ///
    /// # Returns
    /// An [`Iterator`] yielding zero or more mutable references to [`Atom`]s representing each
    /// argument.
    #[inline]
    pub fn args_mut(&mut self) -> impl Iterator<Item = &mut Atom> { self.args.iter_mut().flat_map(|t| t.args.content.values_mut()).into_iter() }

    /// Returns whether this atom has any variables.
    ///
    /// # Returns
    /// False if it has, true if it hasn't.
    #[inline]
    pub fn is_grounded(&self) -> bool {
        match &self.args {
            Some(args) => args.args.content.values().all(Atom::is_grounded),
            None => false,
        }
    }

    /// Returns an iterator over the internal variables.
    ///
    /// # Returns
    /// Some [`Iterator`] over [`Ident`] (references).
    #[inline]
    pub fn vars(&self) -> impl Iterator<Item = &Ident> { self.args.iter().flat_map(|args| args.args.content.values().flat_map(Atom::vars)) }

    /// Returns an iterator over the internal variables.
    ///
    /// # Returns
    /// Some [`Iterator`] over [`Ident`] (mutable references).
    #[inline]
    pub fn vars_mut(&mut self) -> impl Iterator<Item = &mut Ident> {
        self.args.iter_mut().flat_map(|args| args.args.content.values_mut().flat_map(Atom::vars_mut))
    }
}
impl Display for Fact {
    #[inline]
    fn fmt(&self, f: &mut Formatter) -> FResult {
        self.ident.fmt(f)?;
        if let Some(args) = &self.args {
            args.fmt(f)?;
        }
        Ok(())
    }
}

/// Defines the (optional) arguments-part of the constructor application.
///
/// # Syntax
/// ```plain
/// (foo, bar(baz), Baz)
/// ```
// NOTE: We implement `Clone`, `Debug`, `Eq`, `Hash` and `PartialEq` manually to prevent an endless
// cycle in deriving that `Punctuated<Atom, Comma>` implements one of those traits (since the
// question of whether it does depends on `Atom`, which transitively depends on `FactArgs`).
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(recursive = "arguments to a fact"))]
#[loc(all)]
pub struct FactArgs {
    /// The parenthesis with the arguments.
    pub args: Parens<Punctuated<Atom, Comma>>,
}
impl Display for FactArgs {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult {
        write!(f, "(")?;
        for (i, arg) in self.args.content.values().enumerate() {
            if i > 0 {
                write!(f, ",")?;
                if f.alternate() {
                    write!(f, " ")?;
                }
            }
            arg.fmt(f)?;
        }
        write!(f, ")")
    }
}



/// Represents variables.
///
/// Does not actually occur in the AST but rather is used to parse identifiers as if they are
/// variables.
///
/// # Syntax
/// ```plain
/// Foo
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, PartialOrd, Ord)]
#[node(lit = "^[A-Z][a-zA-Z0-9_]*")]
pub struct Var {
    pub value: String,
    pub loc:   Loc,
}
impl From<Var> for Ident {
    #[inline(always)]
    fn from(Var { value, loc }: Var) -> Self { Self { value, loc } }
}

/// Represents identifiers.
///
/// # Syntax
/// ```plain
/// foo
/// ```
#[derive(Clone, Debug, Eq, Hash, Located, Node, PartialEq, PartialOrd, Ord, Visit, VisitMut)]
#[node(lit = "^[a-z][a-zA-Z0-9_]*")]
pub struct Ident {
    /// The value of the identifier itself.
    #[visit(skip)]
    pub value: String,
    /// Where we found it.
    pub loc:   Loc,
}
impl Ident {
    /// Creates a new identifier that's not attached to any source.
    ///
    /// # Arguments
    /// - `value`: The value of the identifier.
    ///
    /// # Returns
    /// A new Ident with  [`Ident::span`] set to [`None`].
    #[inline]
    pub const fn new(value: String) -> Self { Self { value, loc: Loc::new() } }
}
impl Display for Ident {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> FResult { write!(f, "{}", self.value) }
}



// Implement all tokens
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace = Whitespace))]
#[node(term = ":-")]
pub struct Arrow(pub Loc);
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace = Whitespace))]
#[node(term = ",")]
pub struct Comma(pub Loc);
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace = Whitespace))]
#[node(term = ".")]
pub struct Dot(pub Loc);
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(sep = |&b: &u8| b.is_ascii_alphanumeric(), whitespace = Whitespace))]
#[node(term = "not")]
pub struct Not(pub Loc);

#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[loc(all)]
pub struct Parens<T> {
    pub open:    ParensOpen,
    #[cfg_attr(feature = "parser", parse(cut))]
    pub content: T,
    pub close:   ParensClose,
}
impl<T> Deref for Parens<T> {
    type Target = T;

    #[inline(always)]
    fn deref(&self) -> &Self::Target { &self.content }
}
impl<T> DerefMut for Parens<T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.content }
}
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace))]
#[node(term = "(")]
pub struct ParensOpen(pub Loc);
#[derive(Clone, Copy, Debug, Eq, Hash, Located, Node, PartialEq, Visit, VisitMut)]
#[cfg_attr(feature = "parser", derive(Parsable))]
#[cfg_attr(feature = "parser", parse(whitespace))]
#[node(term = ")")]
pub struct ParensClose(pub Loc);



pub struct Whitespace;
impl Parsable<u8> for Whitespace {
    type Formatter = &'static str;
    type Error = !;

    #[inline(always)]
    fn expects() -> Self::Formatter { "whitespace" }

    #[inline]
    fn parse(
        mut input: ast_toolkit2::nibble::Slice<u8>,
    ) -> Result<(Self, ast_toolkit2::nibble::Slice<u8>), ast_toolkit2::nibble::NibbleError<Self::Formatter, Self::Error>> {
        let mut did_anything = true;
        while did_anything {
            // Pop whitespace
            let rem = input.pop_whitespace();
            did_anything = rem.len() < input.len();
            input = rem;

            // Pop any comments
            let (head, rem) = input.head_slice(2);
            if head == b"//" {
                input = rem;
                // Pop until we find a newline
                while let (Some(head), rem) = input.head() {
                    input = rem;
                    if head == b'\n' {
                        break;
                    }
                }
                did_anything = true;
            }
        }
        Ok((Self, input))
    }
}
