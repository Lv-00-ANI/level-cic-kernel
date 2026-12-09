/* test_pol_ops.c - the polarity algebra, pinned cell by cell
 *
 * ## Why this exists
 *
 * `lz2_pol_flip` / `lz2_pol_plus` / `lz2_pol_times` decide how a variable's position
 * composes through the positivity judgement, and until now no criterion called any of
 * them -- only `lz2_pol_valid` was exercised. A comment elsewhere claimed nine
 * `pol_plus_*` / `pol_times_*` comparison criteria pinned the combinations; this package
 * had none.
 *
 * ## What is pinned
 *
 * The contracts in `pos.h` state the tables outright, so the criteria are a transcription
 * of those tables. Two properties are checked beyond the tables:
 *
 *   - `flip` is an involution and is total on the three values
 *   - `plus` resolves a conflict to negative (never to positive)
 *
 * The second is load-bearing: a variable that occurs both positively and negatively must
 * not be approved, so `plus(Pos, Neg)` must be `Neg`, not `Pos` and not `Absent`.
 */
#include "pos.h"

#include <stdio.h>

static int g_pass = 0;
static int g_fail = 0;

static void ck(int cond, const char *what)
{
    if (cond) {
        g_pass += 1;
    } else {
        printf("  FAIL  %s\n", what);
        g_fail += 1;
    }
}

static const lz2_pol V[3] = { LZ2_POL_ABSENT, LZ2_POL_POS, LZ2_POL_NEG };
static const char *const N[3] = { "Absent", "Pos", "Neg" };

int main(void)
{
    int i, j;

    /* ---- flip ---- */
    ck(lz2_pol_flip(LZ2_POL_ABSENT) == LZ2_POL_ABSENT, "flip(Absent) = Absent");
    ck(lz2_pol_flip(LZ2_POL_POS) == LZ2_POL_NEG, "flip(Pos) = Neg");
    ck(lz2_pol_flip(LZ2_POL_NEG) == LZ2_POL_POS, "flip(Neg) = Pos");

    for (i = 0; i < 3; i += 1) {
        char buf[96];

        snprintf(buf, sizeof buf, "**flip is an involution: flip(flip %s) = %s**", N[i], N[i]);
        ck(lz2_pol_flip(lz2_pol_flip(V[i])) == V[i], buf);
    }

    /* ---- plus: the nine cells of the contract ---- */
    ck(lz2_pol_plus(LZ2_POL_ABSENT, LZ2_POL_ABSENT) == LZ2_POL_ABSENT, "Absent (+) Absent = Absent");
    ck(lz2_pol_plus(LZ2_POL_ABSENT, LZ2_POL_POS) == LZ2_POL_POS, "Absent (+) Pos = Pos");
    ck(lz2_pol_plus(LZ2_POL_ABSENT, LZ2_POL_NEG) == LZ2_POL_NEG, "Absent (+) Neg = Neg");
    ck(lz2_pol_plus(LZ2_POL_POS, LZ2_POL_ABSENT) == LZ2_POL_POS, "Pos (+) Absent = Pos");
    ck(lz2_pol_plus(LZ2_POL_POS, LZ2_POL_POS) == LZ2_POL_POS, "Pos (+) Pos = Pos");
    ck(lz2_pol_plus(LZ2_POL_POS, LZ2_POL_NEG) == LZ2_POL_NEG,
       "**Pos (+) Neg = Neg** (a conflict resolves to negative)");
    ck(lz2_pol_plus(LZ2_POL_NEG, LZ2_POL_ABSENT) == LZ2_POL_NEG, "Neg (+) Absent = Neg");
    ck(lz2_pol_plus(LZ2_POL_NEG, LZ2_POL_POS) == LZ2_POL_NEG,
       "**Neg (+) Pos = Neg** (conflict is negative either way round)");
    ck(lz2_pol_plus(LZ2_POL_NEG, LZ2_POL_NEG) == LZ2_POL_NEG, "Neg (+) Neg = Neg");

    /* commutativity over all nine pairs -- a property, not a table row */
    for (i = 0; i < 3; i += 1) {
        for (j = 0; j < 3; j += 1) {
            char buf[96];

            snprintf(buf, sizeof buf, "**plus is commutative: %s (+) %s**", N[i], N[j]);
            ck(lz2_pol_plus(V[i], V[j]) == lz2_pol_plus(V[j], V[i]), buf);
        }
    }

    /* a conflict never yields positive */
    ck(lz2_pol_plus(LZ2_POL_POS, LZ2_POL_NEG) != LZ2_POL_POS,
       "**a Pos/Neg conflict is never resolved to Pos**");
    ck(lz2_pol_plus(LZ2_POL_NEG, LZ2_POL_POS) != LZ2_POL_POS,
       "**nor in the other argument order**");

    /* ---- times: the nine cells of the contract ---- */
    ck(lz2_pol_times(LZ2_POL_ABSENT, LZ2_POL_ABSENT) == LZ2_POL_ABSENT, "Absent (x) Absent = Absent");
    ck(lz2_pol_times(LZ2_POL_ABSENT, LZ2_POL_POS) == LZ2_POL_ABSENT, "Absent (x) Pos = Absent");
    ck(lz2_pol_times(LZ2_POL_ABSENT, LZ2_POL_NEG) == LZ2_POL_ABSENT, "Absent (x) Neg = Absent");
    ck(lz2_pol_times(LZ2_POL_POS, LZ2_POL_ABSENT) == LZ2_POL_ABSENT, "Pos (x) Absent = Absent");
    ck(lz2_pol_times(LZ2_POL_POS, LZ2_POL_POS) == LZ2_POL_POS, "Pos (x) Pos = Pos");
    ck(lz2_pol_times(LZ2_POL_POS, LZ2_POL_NEG) == LZ2_POL_NEG, "Pos (x) Neg = Neg");
    ck(lz2_pol_times(LZ2_POL_NEG, LZ2_POL_ABSENT) == LZ2_POL_ABSENT, "Neg (x) Absent = Absent");
    ck(lz2_pol_times(LZ2_POL_NEG, LZ2_POL_POS) == LZ2_POL_NEG,
       "**Neg (x) Pos = Neg** (nested occurrence is flipped)");
    ck(lz2_pol_times(LZ2_POL_NEG, LZ2_POL_NEG) == LZ2_POL_POS,
       "**Neg (x) Neg = Pos** (double flip returns to positive)");

    /* the reason flip exists */
    for (i = 0; i < 3; i += 1) {
        char buf[96];

        snprintf(buf, sizeof buf, "**Neg (x) %s = flip %s**", N[i], N[i]);
        ck(lz2_pol_times(LZ2_POL_NEG, V[i]) == lz2_pol_flip(V[i]), buf);
    }

    /* Absent is the zero of both compositions */
    for (i = 0; i < 3; i += 1) {
        char buf[96];

        snprintf(buf, sizeof buf, "**plus is left-zero for %s**", N[i]);
        ck(lz2_pol_plus(LZ2_POL_ABSENT, V[i]) == V[i], buf);
        snprintf(buf, sizeof buf, "**times is left-absorbing for %s**", N[i]);
        ck(lz2_pol_times(LZ2_POL_ABSENT, V[i]) == LZ2_POL_ABSENT, buf);
    }

    /* ---- name and validity are total ---- */
    ck(lz2_pol_valid(LZ2_POL_ABSENT) && lz2_pol_valid(LZ2_POL_POS) && lz2_pol_valid(LZ2_POL_NEG),
       "valid accepts the three enumerators");
    ck(!lz2_pol_valid((lz2_pol)3), "valid rejects 3");
    ck(!lz2_pol_valid((lz2_pol)255), "valid rejects 255");
    ck(lz2_pol_name(LZ2_POL_ABSENT) != NULL && lz2_pol_name(LZ2_POL_POS) != NULL &&
       lz2_pol_name(LZ2_POL_NEG) != NULL, "name is non-NULL for the three values");
    ck(lz2_pol_name((lz2_pol)99) != NULL, "name is non-NULL even out of range");

    printf("\n======================================================================\n");
    printf("PASS %d/%d\n", g_pass, g_pass + g_fail);
    return g_fail == 0 ? 0 : 1;
}
