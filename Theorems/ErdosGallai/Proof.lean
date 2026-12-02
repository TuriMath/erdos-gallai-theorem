import Theorems.ErdosGallai.Equiv
import Theorems.ErdosGallai.Sufficiency

/-!
# Erdős–Gallai theorem: proof

Necessity (`Necessity.lean`): double counting plus the handshaking lemma.
Sufficiency (`Sufficiency.lean`): EG inequalities ⇒ Koren's edge-count criterion ⇒ graphic,
following Isaak–West, *The edge-count criterion for graphic lists*, EJC 17 (2010) #N36.
We prove statement B and transfer it to A along the locked equivalence.
-/

namespace TuriMath.ErdosGallai

open Finset

theorem B_statement : B.Statement := by
  intro n d hs
  refine ⟨B.isGraphic_imp_EG, fun hEG => ?_⟩
  obtain ⟨E, hdiag, hdeg⟩ := Suff.realize _ (univ : Finset (Fin n)) d le_rfl hEG.1
    (Suff.ecc_of_eg d hs hEG)
  refine ⟨fun i j => decide (s(i, j) ∈ E), ⟨?_, ?_⟩, ?_⟩
  · intro i j
    simp only [Sym2.eq_swap]
  · intro i
    simpa using fun h => hdiag _ h (Sym2.mk_isDiag_iff.mpr rfl)
  · intro i
    rw [← hdeg i (mem_univ _)]
    unfold B.deg Suff.deg
    simp

theorem main : A.Statement := equiv.mpr B_statement

end TuriMath.ErdosGallai
