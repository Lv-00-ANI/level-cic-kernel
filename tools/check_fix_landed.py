#!/usr/bin/env python3
"""check_fix_landed.py - every fix this session CLAIMED must appear in CODE, not only in a comment.

Why (round 629): I "fixed" `lz2_rem_ok`'s overflow by editing the **equivalence table inside its comment** --
the defect stayed, the record said "fixed", and only an independent audit found it by measuring the body.
A claim that lives in a comment is indistinguishable from a claim that was not implemented.

This gate takes a registry of (file, snippet) pairs that the round records assert were applied, strips comments
from the file, and requires each snippet to be present. A snippet found only inside comments FAILS with a
message that says so.
"""
import io
import os
import re
import sys

sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8", errors="replace")

SRC = os.path.join("src", "kernel2")

# (file, snippet-in-code, the round that claims it)
CLAIMS = [
    ("stackcap.h", "return (used <= cap) && (need <= cap - used);", "R628"),
    ("stackcap.h", "return !lz2_rem_ok(used, need, cap);", "R628"),
    ("infer.c", "e = inf_pi_at(c, m_w, n_indices, &d0, &body);", "R612"),
    ("infer.c", "if (inf_idx_has_var(c->a, pv, 0u)) {", "R596"),
    ("infer.c", "case LZ2_TAG_COUNT:\n        return 1;", "R603"),
    ("term.c", "if (args == NULL) {", "R620"),
    ("term.c", "if (out == NULL) return LZ_E_INTERNAL;", "R622"),
    ("term.c", "if (a == NULL) return LZ_E_INTERNAL;", "R631"),
    ("term.c", "return (uint16_t)(x - 1u);", "R491"),
    ("term.c", "if (nterms > a->nterms) return;", "R564"),
    ("conv.c", "if (t == u && hooks->fuel->red > 0u && lz2_get(a, t) != NULL) return lz2_v_yes();", "R590"),
    ("conv.c", "if (hooks->fuel->red < 2u) return lz2_v_inc(LZ2_CUT_FUEL, t);", "R573"),
    ("term.c", "if (nx != 0u && nx > (uint32_t)a->ntbl) return LZ_E_INTERNAL;", "(pre-existing control)"),
    ("subst.c", "if (offset == 0u) {", "R558"),
    ("whnf.c", "if (fuel.depth == 0u) {", "R547"),
    ("whnf.c", "if (d == NULL || d->ids == NULL) return LZ_E_INTERNAL;", "R535"),
    ("name_eval.c", "if (n->tag != (uint8_t)NE_APP && n->tag != (uint8_t)NE_CONST) { *out = cur; return LZ_OK; }", "R504"),
    ("name_eval.c", "if (n->a >= 0xF0000000u) return LZ_E_BAD_REF;", "R513"),
    ("theta.c", "for (j = th->sp; j > 0u; j -= 1u) {", "R534"),
    ("kernel_flow.c", "k->th = NULL;\n        return e;", "R508"),    ("sig.c", "lz2_arena_rewind(a, t0, b0);", "R565"),
    ("obj.c", "static uint32_t cid_home(uint32_t cid, uint32_t mask) {", "R416 (one hash, 6 sites)"),
    ("obj.c", "if (p->magic != LZ2_OBJ_POOL_MAGIC) return LZ_E_INTERNAL;", "OBJ-MAGIC"),
    ("kernel_flow.c", "k->last_fuel = fo;", "R504 (conv budget copy)"),
    ("kernel_flow.c", "fo = k->fuel;", "R504"),
    ("testif.c", "lz2_inf_fill_env(NULL, &c.env_buf);", "R523 (D1 NULL env)"),
    ("testif.c", "c.env = &c.env_buf;", "R523 (D2 use-after-scope)"),
    ("argcheck.c", "if (a == NULL || th == NULL) return lz2_v_err(LZ_E_INTERNAL, sig);", "argcheck precondition"),
    ("sig.c", "static lz2_err declare_inductive_body(", "R565 (wrapper split)"),
    ("theta.c", "if (th->names == NULL) {", "R534 (name lookup guard)"),
    ("conv.c", "if (xa != xb) return lz2_v_no();", "R575 (Construct idx compare; it lives in conv.c)"),
    ("conv.c", "return conv_table_pair(a, env, delta, hooks, depth, rpi_depth, sub, ta, tb);", "R575"),
    ("name_eval.c", "if (n->a < ns->sp) return LZ_E_BAD_DEBRUIJN;", "R513 (var range guard)"),
    ("whnf.c", "ops->is_transparent(env_ctx, hn->a) &&", "R535 (delta decidable; gate needed no change)"),
    ("rewrite.c", "lz2_term  res[LZ2_MAX_STRUCT_DEPTH * LZ2_RES_PER_LEVEL + 1u];",
     "R696 D1 (result stack sized to the real worst case: Fix leaves 4 per level)"),
    ("rewrite.c", "if (lz2_rem_short(s->rp, 1u,", "R696 D1 (need=1, not 0: rp == cap wrote out of bounds)"),
    ("term.c", "a->magic = LZ_ARENA_MAGIC;\n        a->gen = g;",
     "R701 D1 (magic/gen published only after the validations)"),
    ("term.c", "if (t->owner != a) return LZ_E_BAD_REF;",
     "R706 D2 (arena identity in lz2_table; `mark` alone cannot tell arenas apart)"),
    ("term.c", "if (x == 0u || y == 0u || x > (lz2_term)a->nterms || y > (lz2_term)a->nterms) return 0;",
     "R707 C1 (validity before identity in both struct_eq versions)"),
    ("term.c", "if (limit == 0u) return 0;",
     "R708 C2 (limit is the SIZE bound; only the stack cap is clamped)"),
    ("obj.h", "#define LZ2_OBJ_LOCATE_NODES ((uint32_t)((LZ2_MAX_TERM_STR_CAP) - 1u))",
     "R709 D1 (locate's trusted region derived from the struct_eq slot cap)"),
    ("obj.c", "lz2_handle h = h_make((uint32_t)e->gen, idx + 1u);",
     "R709 D2 (locate's conflict handle carries the generation)"),
    ("obj.c", "obj_name_remove(p, e->name_hash, slot);",
     "R710/R711 D3 (one `ent_release`; both release paths remove the name key)"),
    ("obj.c", "static void ent_release(lz2_obj_pool *p, struct lz2_obj_ent *e, uint32_t slot)",
     "R711 (one dying-entry cleanup, called by both release paths)"),
    ("obj.c", "p->ents[slot1 - 1u].name_next = obj_name_slot(p)[at];",
     "R715 (name index chains duplicates instead of linear-probing them)"),
    ("obj.c", "type_id == LZ2_OBJ_TYPE_KIND)) {",
     "R716 D4 (create refuses KIND: only kind_register may assign a kind number)"),
    ("conv.h", "#define LZ2_CONV_EQ_NODES ((uint32_t)((LZ2_MAX_TERM_STR_CAP) - 1u))",
     "R720 (conv's trusted region derived from struct_eq's slot cap -- no more false NO)"),
    ("conv.c", "if (hooks->fuel->red == 0u) return lz2_v_inc(LZ2_CUT_FUEL, 0u);",
     "R721 (table comparisons charge fuel; before this the path charged nothing)"),
]


def strip_comments(text):
    out = []
    i = 0
    n = len(text)
    while i < n:
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            i = n if j < 0 else j + 2
            out.append(" ")
            continue
        if text.startswith("//", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def main():
    fails = []
    for fname, snippet, round_tag in CLAIMS:
        path = os.path.join(SRC, fname)
        if not os.path.exists(path):
            fails.append("%s: file missing" % fname)
            continue
        raw = io.open(path, encoding="utf-8", errors="replace").read()
        code = strip_comments(raw)
        pos = code.find(snippet)
        if pos < 0:
            where = "only inside COMMENTS" if snippet in raw else "nowhere"
            fails.append("%s (%s): snippet %s" % (fname, round_tag, where))
    if fails:
        print("check_fix_landed: FAIL  %d claim(s) are not present in CODE:" % len(fails))
        for f in fails:
            print("    " + f[:120])
        print("  (round 629: a 'fix' that landed in a comment is not a fix)")
        return 1
    print("check_fix_landed: PASS  %d/%d claimed fixes are present in CODE (comments stripped)"
          % (len(CLAIMS), len(CLAIMS)))
    return 0


if __name__ == "__main__":
    sys.exit(main())