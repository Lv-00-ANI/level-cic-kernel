/* pos.h -- the polarity algebra of a type variable at one position.
 *
 * WHAT THIS MODULE DOES
 *
 *   Defines the three-valued polarity domain used by the positivity judgement, and the
 *   two composition operators on it. A polarity records how a type variable occurs at a
 *   position of a constructor argument: not at all, positively, or negatively.
 *
 *   `flip` is the polarity seen after crossing one function arrow; `plus` composes two
 *   occurrences at the same position; `times` composes an outer occurrence with the
 *   occurrence of the whole subterm. The judgement that assigns a polarity to a
 *   signature lives in posjudge; this module contains only the algebra, and depends on
 *   nothing.
 *
 * THE ONE PROPERTY THAT MATTERS
 *
 *   The domain has exactly three values. There is no fourth "unknown" value, and no
 *   function returns an error: every input maps to a value in the domain. This is not a
 *   simplification. The positivity judgement is defined so that every syntactic form
 *   has a polarity, including the forms it cannot analyse, which are assigned the
 *   conservative value. A fourth value would move that decision into every caller.
 *
 *   Because the domain is closed, a `switch` over it can be checked exhaustively by the
 *   compiler. The build uses `-Wswitch -Werror=switch`, so omitting a case is a
 *   compilation failure rather than a silent default that happens to return an
 *   acceptable value on the current tests.
 *
 * OUT-OF-RANGE INPUTS
 *
 *   A C enumeration can hold values outside its enumerators, so the algebra functions
 *   first test their arguments with `lz2_pol_valid`. A value outside the domain is
 *   answered with absent: absent is the value that contributes nothing to either
 *   composition, so a caller that ignored the test cannot thereby turn a variable
 *   negative. The two composition operators perform this test; `flip` relies on the
 *   exhaustive switch plus a final return for the same result.
 *
 * WHAT THIS MODULE DOES NOT DO
 *
 *   It does not inspect terms, signatures or the local context, and it does not decide
 *   whether a declaration is positive. Its header mentions no type from the term,
 *   environment or reduction layers, so the operation "unfold a constant here" cannot
 *   be expressed against this interface at all.
 */
#ifndef LZ2_POS_H
#define LZ2_POS_H

/* The polarity of one occurrence: absent, positive, negative.
 *
 * The numbering is part of the interface only in that zero means "no occurrence"; no
 * code depends on the other two values being adjacent. */
typedef enum {
    LZ2_POL_ABSENT = 0,   /* the variable does not occur */
    LZ2_POL_POS    = 1,   /* the variable occurs in positive position */
    LZ2_POL_NEG    = 2    /* the variable occurs in negative position */
} lz2_pol;

/* Polarity under one function arrow (an involution: flip(flip p) is p).
 *
 *   flip(Absent) = Absent    flip(Pos) = Neg    flip(Neg) = Pos
 *
 * The involution is what makes "cross an even number of arrows" disappear; a caller
 * that needs to cross an odd number must apply this function an odd number of times. */
lz2_pol lz2_pol_flip(lz2_pol p);

/* Composition of two occurrences at the same position.
 *
 *   Absent (+) b = b            a (+) Absent = a
 *   Pos    (+) Pos = Pos        Neg (+) Neg = Neg
 *   Pos    (+) Neg = Neg        Neg (+) Pos = Neg
 *
 * A conflict is resolved to negative. The direction is deliberate: negative is the
 * value that forbids the declaration, so an occurrence that is both positive and
 * negative must not be approved by accident. */
lz2_pol lz2_pol_plus(lz2_pol a, lz2_pol b);

/* Composition of an outer occurrence with the occurrence of the nested subterm.
 *
 *   Absent (x) b = Absent       a (x) Absent = Absent
 *   Pos    (x) b = b            Neg (x) b = flip b
 *
 * The second row is the reason `flip` exists: a nested occurrence under a negative
 * position has its polarity reversed. */
lz2_pol lz2_pol_times(lz2_pol a, lz2_pol b);

/* Whether a value lies in the domain. Diagnostic only; not part of any decision.
 *
 * Returns 0 for every value outside the three enumerators. Callers that read a
 * polarity from untrusted storage use this before applying the algebra. */
int lz2_pol_valid(lz2_pol p);

/* Printable name, for diagnostics. Out-of-range values yield "?". */
const char *lz2_pol_name(lz2_pol p);

#endif /* LZ2_POS_H */
