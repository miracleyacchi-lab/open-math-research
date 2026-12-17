# Direct-grid alternative for Square H2 (2026-12-17 JST)
 
The already accepted Square61 endpoint and all associated proof sources are unchanged.
The two prospective R3 anchor reductions passed the archived official checker
(run 50023013884, artifact 17101023146); see ANCHOR_ACCEPTED_20261217.json.
This is not an official PR, because the parent reduction is not yet merged.

## Exact numerical investigation

Pinned inputs: Square61.lean SHA256
978b9f73676c178409225be2e65e4e3cd1f509a383c8949505314ac22890d9b0.
SeedFamily.lean: draw, factors, scaleInt, input; base/Diagonal.lean: scale;
current/Flatsq.lean: LiteralParameterGlue.crossAt, crossEq, entry, jointMatrix,
spans, bounded_of_modular; integration/SquareTemplates.lean: from_templates.
All are in branch commit 1d04049710908e02ca0a5b341d3ee26518c47f86.

The checked local/joint certificates do not on their own prove the cross
blocks at the same point configuration. The old proof uses complex
nonvanishing/intersection and bounded-grid transfer. We tested a distinct
export path: take the scaled factor coordinates modulo 1009, in [0,1008].
This preserves the previously checked joint matrix over ZMod 1009. Every
one of the 61 grid bounds D=2*a*m*m+1 is at least 11521.

For ordered distinct heads b,c, write each slice family as f_uv in F^a,
u,v in {0,1}. Cross equations are
  diag(y_b,0) X_b f_0v + diag(y_b,1) X_b f_1v = 0
  diag(z_c,0) X_c f_u0 + diag(z_c,1) X_c f_u1 = 0.
The scripts construct exactly these equations, up to row/column order.
audit_cross.py checks all 54526 matrices over F1009, 54478 full rank.
audit_cross_alternate.py independently reconstructs 122 controls and
all 48 exceptions using integer entries before reduction. 47 exceptions
are full rank over F1013; one over F1019. Thus every cross block of the
same residue-coordinate integer configuration has full rank over C.
No coordinate is changed between primes. This is an exact external
arithmetic check, not yet kernel verification.

The half-size cross test: where X_b is invertible and each pair
(y_b,0(t),y_b,1(t)) is nonzero, set
  X_b f_0v=-diag(y_b,1)g_v,
  X_b f_1v= diag(y_b,0)g_v.
This is a bijection from g_0,g_1 to the solutions of the b equations.
For T=X_c X_b^{-1}, P=-T diag(y_b,1), Q=T diag(y_b,0),
the remaining equations have block matrix
  [diag(z_c,0)P  diag(z_c,1)P]
  [diag(z_c,0)Q  diag(z_c,1)Q].
Thus the original nullity equals its nullity, and original rank equals
2a plus compressed rank. audit_cross_half.py checks assumptions and
the identity of ranks for all 54526 ordered pairs: no fallback needed.
Measured Python times: 58.70s full, 23.80s half, about 2.47x speedup.
These measurements are not Lean times.

## Proposed Lean export route

1. The new standalone DirectModularGrid.lean proves a general modular
   right-inverse and kernel lift, and direct bounded grid transfer
   **when a full modular tangent witness is available**. The generic
   modular kernel lemma allows different primes for different cross
   blocks. This file is a candidate until the separate run passes.
2. Generalize the checked local/cross-to-conormal implication to expose
   the fixed X,Y,Z witness instead of an existential point placement.
   Canonical residues preserve the joint rank via 1009, and each cross
   rank lifts via its own prime. This avoids any need for simultaneous
   generic-point selection in the alternative construction.
3. Formalize the half-size cross lemma and a compact checker using actual
   data, reusing certificate blocks and invertible X_b proofs. Test
   elapsed time and peak RSS on a small case before choosing whether to
   use this alternative for submission. A full external arithmetic
   check is not a Lean proof. 54526 cross checks could cost more in Lean
   than the old symbolic bridge, so keep that bridge and use the faster
   verified approach only. No claim that the final submission is ready.

Reproduce in Python with numpy:
  python audit_cross.py PATH/TO/Square61.lean cross_audit.json
  python audit_cross_alternate.py PATH/TO/Square61.lean cross_audit.json cross_alternate.json
  python audit_cross_half.py PATH/TO/Square61.lean cross_audit.json cross_half.json
