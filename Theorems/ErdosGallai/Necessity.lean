import Theorems.ErdosGallai.B

/-! # Erdős–Gallai, necessity direction (graphic ⇒ EG condition), WIP helper for Proof.lean -/

namespace TuriMath.ErdosGallai.B

open Finset

theorem isGraphic_inequality {n : ℕ} {d : Fin n → ℕ} (h : IsGraphic n d) (k : ℕ) :
    ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), d i ≤
      k * (k - 1) + ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k := by
  obtain ⟨adj, ⟨hs, hl⟩, hd⟩ := h
  set P := univ.filter (fun i : Fin n => i.val < k) with hP
  set Q := univ.filter (fun i : Fin n => k ≤ i.val) with hQ
  have hPc : P.card ≤ k := by
    calc P.card ≤ (range k).card := by
          apply card_le_card_of_injOn (fun i => i.val)
          · intro i hi; simp [hP] at hi; simpa using hi
          · intro a _ b _ h; exact Fin.ext h
      _ = k := card_range k
  let a : Fin n → Fin n → ℕ := fun i j => if adj i j = true then 1 else 0
  have hdeg : ∀ i, d i = ∑ j, a i j := by
    intro i; rw [← hd i]; unfold deg; rw [card_filter]
  have hsplit : ∑ i ∈ P, d i = ∑ i ∈ P, ∑ j ∈ P, a i j + ∑ i ∈ P, ∑ j ∈ Q, a i j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hdeg i, ← sum_filter_add_sum_filter_not univ (fun j : Fin n => j.val < k)]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext j; simp [hQ]
  have h1 : ∑ i ∈ P, ∑ j ∈ P, a i j ≤ P.card * (P.card - 1) := by
    calc ∑ i ∈ P, ∑ j ∈ P, a i j ≤ ∑ i ∈ P, (P.card - 1) := by
          refine sum_le_sum fun i hi => ?_
          calc ∑ j ∈ P, a i j ≤ ∑ j ∈ P.erase i, 1 := by
                rw [← add_sum_erase P _ hi]
                have : a i i = 0 := by simp [a, hl i]
                rw [this, zero_add]
                exact sum_le_sum fun j _ => by simp only [a]; split_ifs <;> simp
            _ = P.card - 1 := by simp [card_erase_of_mem hi]
      _ = P.card * (P.card - 1) := by simp
  have h1' : P.card * (P.card - 1) ≤ k * (k - 1) := Nat.mul_le_mul hPc (by omega)
  have h2 : ∑ i ∈ P, ∑ j ∈ Q, a i j ≤ ∑ j ∈ Q, min (d j) k := by
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    refine le_min ?_ ?_
    · calc ∑ i ∈ P, a i j ≤ ∑ i, a i j := sum_le_sum_of_subset (subset_univ _)
        _ = ∑ i, a j i := sum_congr rfl fun i _ => by simp [a, hs i j]
        _ = d j := (hdeg j).symm
    · calc ∑ i ∈ P, a i j ≤ ∑ i ∈ P, 1 := sum_le_sum fun i _ => by simp only [a]; split_ifs <;> simp
        _ ≤ k := by simpa using hPc
  omega

theorem isGraphic_even {n : ℕ} {d : Fin n → ℕ} (h : IsGraphic n d) : Even (∑ i, d i) := by
  obtain ⟨adj, ⟨hs, hl⟩, hd⟩ := h
  classical
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => adj i j = true
      symm := ⟨fun i j h => by simpa [hs i j] using h⟩
      loopless := ⟨fun i h => by simp [hl i] at h⟩ }
  have : ∑ i, d i = ∑ i, G.degree i := by
    refine sum_congr rfl fun i _ => ?_
    rw [← hd i, ← SimpleGraph.card_neighborFinset_eq_degree]
    unfold deg
    congr 1
    ext j; simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]; rfl
  rw [this, SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

theorem isGraphic_imp_EG {n : ℕ} {d : Fin n → ℕ} (h : IsGraphic n d) : EGCondition n d :=
  ⟨isGraphic_even h, fun k _ _ => isGraphic_inequality h k⟩

end TuriMath.ErdosGallai.B
