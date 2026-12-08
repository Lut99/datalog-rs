//  PARSER.rs
//    by Lut99
//
//  Description:
//!   Does what little manual implementation is left for the AST.
//

use ast_toolkit2::loc::Loc;
use ast_toolkit2::nibble::error::Needed;
use ast_toolkit2::nibble::{NibbleError, Parsable, Slice};

use crate::ast::{Ident, Var, Whitespace};


/***** HELPER FUNCTIONS *****/
pub(crate) fn parse_ident<'s>(
    expects: &'static str,
    init: impl FnOnce(&u8) -> bool,
    input: Slice<'s, u8>,
) -> Result<((String, Loc), Slice<'s, u8>), NibbleError<&'static str, !>> {
    // Pop any whitespace
    let (_, rem) = Whitespace::parse(input).unwrap();

    // Find the initial character and assert it's one of identifiers
    let (Some((head, mut loc)), mut rem) = rem.head_loc() else {
        return Err(NibbleError::NotEnough(expects, Needed::AtLeast(1), rem.error_loc()));
    };
    if !init(&head) {
        return Err(NibbleError::Unmatched(expects, loc));
    }

    // Else, keep track of `head` and...
    let mut value = String::with_capacity(1);
    // SAFETY: This is OK because we assert `head` is, on its own, a valid char
    value.push(unsafe { char::from_u32_unchecked(head as u32) });

    // Start popping from the start as long as we find valid identifier characters
    while let (Some((head, l)), r) = rem.head_loc() {
        if !head.is_ascii_alphanumeric() && head != b'_' {
            return Ok(((value, loc), rem));
        }
        // SAFETY: This is OK because we assert `head` is, on its own, a valid char
        value.push(unsafe { char::from_u32_unchecked(head as u32) });
        loc.extend(l);
        rem = r;
    }

    // If we got here, then the entire remainder of the slice is a valid identifier
    Ok(((value, loc), rem))
}





/***** IMPLS *****/
impl Parsable<u8> for Var {
    type Formatter = &'static str;
    type Error = !;

    #[inline(always)]
    fn expects() -> Self::Formatter { "a variable" }

    #[inline]
    fn parse(input: Slice<u8>) -> Result<(Self, Slice<u8>), NibbleError<Self::Formatter, Self::Error>> {
        parse_ident(Self::expects(), u8::is_ascii_uppercase, input).map(|((value, loc), rem)| (Self { value, loc }, rem))
    }
}

impl Parsable<u8> for Ident {
    type Formatter = &'static str;
    type Error = !;

    #[inline(always)]
    fn expects() -> Self::Formatter { "an identifier" }

    #[inline]
    fn parse(input: Slice<u8>) -> Result<(Self, Slice<u8>), NibbleError<Self::Formatter, Self::Error>> {
        parse_ident(Self::expects(), u8::is_ascii_lowercase, input).map(|((value, loc), rem)| (Self { value, loc }, rem))
    }
}
