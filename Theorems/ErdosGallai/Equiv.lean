import Theorems.ErdosGallai.A
import Theorems.ErdosGallai.B

/-!
# Erdős–Gallai: A ↔ B

A phrases "degree sequence" via an abstract vertex type `V ≃ Fin n` and Mathlib's `SimpleGraph`;
B uses a Boolean adjacency matrix on `Fin n`. We match them: a graph on `V` transports to a
matrix along the labelling, and a symmetric irreflexive matrix is a `SimpleGraph (Fin n)`.
The inequality parts are syntactically the same, and `Antitone` matches `Sorted`.
-/

namespace TuriMath.ErdosGallai

open Finset

theorem isDegreeSequence_iff_isGraphic {n : ℕ} (d : Fin n → ℕ) :
    A.IsDegreeSequence d ↔ B.IsGraphic n d := by
  constructor
  · rintro ⟨V, _, G, _, f, hf⟩
    classical
    refine ⟨fun i j => decide (G.Adj (f i) (f j)), ⟨?_, ?_⟩, ?_⟩
    · intro i j
      exact decide_eq_decide.mpr (G.adj_comm _ _)
    · intro i; simp
    · intro i
      rw [← hf i, ← SimpleGraph.card_neighborFinset_eq_degree]
      unfold B.deg
      refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro a _ b _ h; exact f.injective h
      · intro v hv
        refine ⟨f.symm v, ?_, by simp⟩
        simpa using hv
  · rintro ⟨adj, ⟨hs, hl⟩, hd⟩
    classical
    let G : SimpleGraph (Fin n) :=
      { Adj := fun i j => adj i j = true
        symm := ⟨fun i j h => by simpa [hs i j] using h⟩
        loopless := ⟨fun i h => by simp [hl i] at h⟩ }
    refine ⟨Fin n, inferInstance, G, inferInstance, Equiv.refl _, fun i => ?_⟩
    rw [← hd i, ← SimpleGraph.card_neighborFinset_eq_degree]
    unfold B.deg
    congr 1
    ext j; simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]; rfl

/-- The two statements are equivalent. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h n d hd
    have := h n d (fun i j hij => hd i j hij)
    rw [← isDegreeSequence_iff_isGraphic] at *
    exact this
  · intro h n d hd
    have := h n d (fun i j hij => hd hij)
    rw [← isDegreeSequence_iff_isGraphic] at this
    exact this

end TuriMath.ErdosGallai
