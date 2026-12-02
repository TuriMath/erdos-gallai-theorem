# ErdosGallai proof notes (Euler, WIP)

Status: necessity (`B.isGraphic_imp_EG`) is done in `Necessity.lean` (builds, no sorry, not yet imported in Theorems.lean).
Sufficiency (EG condition ⇒ graphic) is NOT done; no Mathlib support exists.

Plan tried: induction on n, Havel–Hakimi laying-off of vertex 0 (max degree Δ) on a "canonical" top-Δ set
T = [1,p-1] ∪ (last r entries of the tie block of value d_Δ), so the reduced sequence stays antitone.
Checked by brute force (/tmp scripts, n ≤ 8): reduced sequence satisfies EG **only with the parity hypothesis**
(e.g. (1,1,1) satisfies all inequalities but not parity).
Easy cases of EG(d') for prefix S'=[1..k]:
 * T ⊆ S' (k ≥ q): use EG(d) at S' (no v) and a_k ≤ Δ.
 * S' ⊆ Y=[1,p-1]: if x=d_Δ ≥ k+1 trivial (Σ ≤ kΔ); else EG(d) at {v}∪S'.
 * Mixed (p ≤ k < q, S' contains non-decremented block entries and misses decremented ones): NOT provable from a
   single prefix instance of EG(d) (checked numerically); parity is needed. This is the open case.
Alternatives not yet tried: Choudum / Tripathi–Venugopalan–West induction on the sum (decrement two entries,
last of their tie blocks); extremal-graph switching proof.

## Session 2 findings (Euler)
- Could not fetch Choudum (1986) or TVW (2010) full text (paywalled/403); Wikipedia only paraphrases.
- Choudum reduction, as paraphrased on Wikipedia: let t = first index with d_t > d_{t+1} (t = n-1 if all equal),
  d' = d with d_t and d_n decremented (drop last term if it becomes 0). `notes/choudum_check.py` confirms for all
  sorted d with EG, n ≤ 6, d_n ≥ 1: (a) d' satisfies EG (sorted in place, no re-sort needed), and
  (b) d' has a realization in which t and n are NON-adjacent (so adding edge tn realizes d). Both (a) and (b) need
  real proofs: (b) is a 2-switch argument (edges tn, yw -> tw, ny with y in N(t)\N[n], w in N(y)\N[t]) that can fail
  to apply and then must use EG; (a) is Choudum's case analysis on k vs t.
- Alternative (Kleitman–Wang on the SMALLEST vertex n, lay off d_n onto last-of-tie-block top entries) has no adjacency
  problem but its EG-preservation again needs parity (mixed prefix case).
- TVW subrealization idea: take G with deg ≤ d maximizing lex degree vector; u = first deficient vertex. Derived moves:
  non-neighbours of u are saturated and have all neighbours < u; if def(u) ≥ 2, no edge inside non-neighbours of u.
  A single EG instance at S = [<u] ∪ N[u] does NOT yet give a contradiction (S need not be a clique); more moves
  (2-switches among earlier vertices) are needed. Not completed.
- Next step for whoever continues: get a rigorous paper proof of (a)+(b) (or the TVW end-game), then formalize.
  Realistic size: 800+ lines of Lean. Necessity is done (Necessity.lean).
