//  PARSER.rs
//    by Lut99
//
//  Description:
//!   Does what little manual implementation is left for the AST.
//

use ast_toolkit2::nibble::{NibbleError, Parsable, Slice};

use super::ast::TransIdent;
use crate::parser::parse_ident;


/***** IMPLS *****/
impl Parsable<u8> for TransIdent {
    type Formatter = &'static str;
    type Error = !;

    #[inline(always)]
    fn expects() -> Self::Formatter { "a transition identifier" }

    #[inline]
    fn parse(input: Slice<u8>) -> Result<(Self, Slice<u8>), NibbleError<Self::Formatter, Self::Error>> {
        parse_ident(Self::expects(), |&b| b == b'#', input).map(|((value, loc), rem)| (Self { value, loc }, rem))
    }
}
