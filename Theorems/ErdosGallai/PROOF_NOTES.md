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
