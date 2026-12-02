import Theorems.ErdosGallai.Necessity

/-!
# Erdős–Gallai, sufficiency (EG condition + even sum ⇒ graphic)

Route (Isaak–West, *The edge-count criterion for graphic lists*, EJC 17 (2010) #N36, case p = 1):

* `ecc_of_eg`: for a non-increasing list, the Erdős–Gallai inequalities imply Koren's
  Edge-Count Criterion (ECC): `∑_{i∈I} d_i + ∑_{j∈J} (n-1-d_j) ≥ |I||J|` for disjoint `I, J`.
* `realize`: a list with even sum satisfying ECC is graphic. Induction on `|W| + ∑ d`, where
  `W` is the set of "active" vertices of a fixed vertex type: drop a zero entry, or subtract one
  from a largest entry `X` and a smallest entry `Y` (`ecc_dec` shows ECC survives, using parity
  in one case), realize the smaller list, and add the edge `XY`, after a single switch
  (Isaak–West Lemma 2, done directly on the graph) if `XY` is already an edge.

Graphs are finite edge sets `E : Finset (Sym2 α)` without loops; the degree of `v` inside `W`
is the number of `w ∈ W` with `s(v, w) ∈ E`.
-/

namespace TuriMath.ErdosGallai.Suff

open Finset

variable {α : Type*} [DecidableEq α]

/-- Degree of `v` towards the active set `W` in the edge set `E`. -/
def deg (W : Finset α) (E : Finset (Sym2 α)) (v : α) : ℕ :=
  (W.filter (fun w => s(v, w) ∈ E)).card

/-- Koren's Edge-Count Criterion on the active set `W` (stated in `ℤ`). -/
def ECC (W : Finset α) (d : α → ℕ) : Prop :=
  ∀ I ⊆ W, ∀ J ⊆ W, Disjoint I J →
    ((I.card : ℤ) * J.card) ≤ ∑ i ∈ I, (d i : ℤ) + ∑ j ∈ J, ((W.card : ℤ) - 1 - d j)

/-- `E` is a loopless edge set realizing `d` on `W`. -/
def Realizes (W : Finset α) (d : α → ℕ) (E : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ E, ¬ e.IsDiag) ∧ ∀ v ∈ W, deg W E v = d v

lemma deg_eq_sum (W : Finset α) (E : Finset (Sym2 α)) (v : α) :
    (deg W E v : ℤ) = ∑ w ∈ W, if s(v, w) ∈ E then (1 : ℤ) else 0 := by
  unfold deg
  rw [card_filter]
  push_cast
  rfl

lemma sum_edge (W : Finset α) {a b : α} (hab : a ≠ b) (ha : a ∈ W) (hb : b ∈ W) (v : α) :
    (∑ w ∈ W, if s(v, w) = s(a, b) then (1 : ℤ) else 0) =
      (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  by_cases hva : v = a
  · subst hva
    have h : ∀ w, s(v, w) = s(v, b) ↔ w = b := by
      intro w
      constructor
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exact absurd h1 hab
      · rintro rfl; rfl
    simp [h, hb, hab]
  · by_cases hvb : v = b
    · subst hvb
      have h : ∀ w, s(v, w) = s(a, v) ↔ w = a := by
        intro w
        constructor
        · intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h⟩
          · exact absurd h1.symm hab
          · exact h
        · rintro rfl; exact Sym2.eq_swap
      simp [h, ha, hva]
    · have h : ∀ w, ¬ s(v, w) = s(a, b) := by
        intro w h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hva h1
        · exact hvb h1
      simp [h, hva, hvb]

lemma deg_insert (W : Finset α) (E : Finset (Sym2 α)) {a b : α} (hab : a ≠ b) (ha : a ∈ W)
    (hb : b ∈ W) (he : s(a, b) ∉ E) (v : α) :
    (deg W (insert s(a, b) E) v : ℤ) =
      deg W E v + ((if v = a then 1 else 0) + (if v = b then 1 else 0)) := by
  rw [deg_eq_sum, deg_eq_sum, ← sum_edge W hab ha hb v, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : s(v, w) = s(a, b)
  · rw [h]; simp [he]
  · simp [mem_insert, h]

lemma deg_erase (W : Finset α) (E : Finset (Sym2 α)) {a b : α} (hab : a ≠ b) (ha : a ∈ W)
    (hb : b ∈ W) (he : s(a, b) ∈ E) (v : α) :
    (deg W (E.erase s(a, b)) v : ℤ) =
      deg W E v - ((if v = a then 1 else 0) + (if v = b then 1 else 0)) := by
  rw [deg_eq_sum, deg_eq_sum, ← sum_edge W hab ha hb v, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : s(v, w) = s(a, b)
  · rw [h]; simp [he]
  · simp [mem_erase, h]

lemma sum_ind (s : Finset α) (a : α) :
    (∑ v ∈ s, if v = a then (1 : ℤ) else 0) = if a ∈ s then 1 else 0 := by
  simp [sum_ite_eq']

/-! ## Deleting a vertex of degree zero -/

lemma ecc_erase {W : Finset α} {d : α → ℕ} {w : α} (hw : w ∈ W) (h0 : d w = 0)
    (hC : ECC W d) : ECC (W.erase w) d := by
  intro I hI J hJ hIJ
  have hwI : w ∉ I := fun h => by simpa using hI h
  have hwJ : w ∉ J := fun h => by simpa using hJ h
  have h := hC (insert w I) (insert_subset hw (hI.trans (erase_subset _ _))) J
    (hJ.trans (erase_subset _ _)) (disjoint_insert_left.mpr ⟨hwJ, hIJ⟩)
  rw [sum_insert hwI, card_insert_of_notMem hwI, h0] at h
  have hW : 1 ≤ W.card := card_pos.mpr ⟨w, hw⟩
  have hc : ((W.erase w).card : ℤ) = W.card - 1 := by
    rw [card_erase_of_mem hw]; omega
  rw [hc]
  have key : ∑ j ∈ J, ((W.card : ℤ) - 1 - 1 - d j) =
      ∑ j ∈ J, ((W.card : ℤ) - 1 - d j) - J.card := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [key]
  push_cast at h
  linarith

lemma realizes_of_erase {W : Finset α} {d : α → ℕ} {w : α} {E' : Finset (Sym2 α)}
    (hw : w ∈ W) (h0 : d w = 0) (hR : Realizes (W.erase w) d E') :
    Realizes W d (E'.filter (fun e => w ∉ e)) := by
  refine ⟨fun e he => hR.1 e (mem_filter.mp he).1, fun v hv => ?_⟩
  by_cases hvw : v = w
  · subst hvw
    rw [h0]
    unfold deg
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x _ hx
    simp at hx
  · rw [← hR.2 v (mem_erase.mpr ⟨hvw, hv⟩)]
    unfold deg
    congr 1
    ext x
    simp only [mem_filter, mem_erase, Sym2.mem_iff]
    constructor
    · rintro ⟨hx, he, hn⟩
      exact ⟨⟨fun h => hn (Or.inr h.symm), hx⟩, he⟩
    · rintro ⟨⟨hxw, hx⟩, he⟩
      refine ⟨hx, he, ?_⟩
      rintro (h | h)
      · exact hvw h.symm
      · exact hxw h.symm

/-! ## ECC survives subtracting one from a largest and a smallest entry -/

lemma ecc_dec {W : Finset α} {d : α → ℕ} {X Y : α} (hX : X ∈ W) (hY : Y ∈ W) (hXY : X ≠ Y)
    (hmax : ∀ v ∈ W, d v ≤ d X) (hmin : ∀ v ∈ W, d Y ≤ d v) (hY1 : 1 ≤ d Y)
    (hev : Even (∑ v ∈ W, d v)) (hC : ECC W d) (d' : α → ℕ)
    (hd' : ∀ v, (d' v : ℤ) = d v - ((if v = X then 1 else 0) + (if v = Y then 1 else 0))) :
    ECC W d' := by
  suffices H : ∀ N (I J : Finset α), I.card + J.card = N → I ⊆ W → J ⊆ W → Disjoint I J →
      ((I.card : ℤ) * J.card) ≤ ∑ i ∈ I, (d' i : ℤ) + ∑ j ∈ J, ((W.card : ℤ) - 1 - d' j) by
    intro I hI J hJ hIJ
    exact H _ I J rfl hI hJ hIJ
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro I J hN hI hJ hIJ
  have hsI : ∑ i ∈ I, (d' i : ℤ) = ∑ i ∈ I, (d i : ℤ) -
      ((if X ∈ I then 1 else 0) + (if Y ∈ I then 1 else 0)) := by
    simp only [hd', sum_sub_distrib, sum_add_distrib, sum_ind]
  have hsJ : ∑ j ∈ J, ((W.card : ℤ) - 1 - d' j) = ∑ j ∈ J, ((W.card : ℤ) - 1 - (d j : ℤ)) +
      ((if X ∈ J then 1 else 0) + (if Y ∈ J then 1 else 0)) := by
    have e : ∀ j, (W.card : ℤ) - 1 - (d' j : ℤ) =
        ((W.card : ℤ) - 1 - d j) + ((if j = X then 1 else 0) + (if j = Y then 1 else 0)) := by
      intro j; rw [hd']; ring
    simp only [e, sum_add_distrib, sum_ind]
  have hS := hC I hI J hJ hIJ
  have hd'le : ∀ v, (d' v : ℤ) ≤ d v := by
    intro v; rw [hd']; split_ifs <;> linarith
  -- Step 1: `J` empty.
  by_cases hJe : J = ∅
  · subst hJe
    simp only [card_empty, Nat.cast_zero, mul_zero, sum_empty, add_zero]
    exact sum_nonneg fun i _ => by positivity
  -- Step 2: drop an entry of `I` that is at least `|J|`.
  by_cases h2 : ∃ i ∈ I, (J.card : ℤ) ≤ d' i
  · obtain ⟨i, hi, hiJ⟩ := h2
    have hIpos : 1 ≤ I.card := card_pos.mpr ⟨i, hi⟩
    have h := ih ((I.erase i).card + J.card) (by rw [card_erase_of_mem hi]; omega) (I.erase i) J
      rfl ((erase_subset _ _).trans hI) hJ (disjoint_of_subset_left (erase_subset _ _) hIJ)
    rw [← add_sum_erase I _ hi]
    have hc : ((I.erase i).card : ℤ) = I.card - 1 := by rw [card_erase_of_mem hi]; omega
    rw [hc] at h
    linarith
  -- Step 3: drop an entry of `J` whose complement-degree is at least `|I|`.
  by_cases h3 : ∃ j ∈ J, (I.card : ℤ) ≤ (W.card : ℤ) - 1 - d' j
  · obtain ⟨j, hj, hjI⟩ := h3
    have hJpos : 1 ≤ J.card := card_pos.mpr ⟨j, hj⟩
    have h := ih (I.card + (J.erase j).card) (by rw [card_erase_of_mem hj]; omega) I (J.erase j)
      rfl hI ((erase_subset _ _).trans hJ) (disjoint_of_subset_right (erase_subset _ _) hIJ)
    rw [← add_sum_erase J _ hj]
    have hc : ((J.erase j).card : ℤ) = J.card - 1 := by rw [card_erase_of_mem hj]; omega
    rw [hc] at h
    linarith
  push_neg at h2 h3
  obtain ⟨j0, hj0⟩ := nonempty_iff_ne_empty.mpr hJe
  have hj0W : j0 ∈ W := hJ hj0
  rw [hsI, hsJ]
  by_cases hXJ : X ∈ J
  · have hXI : X ∉ I := fun h => disjoint_left.mp hIJ h hXJ
    simp only [hXJ, hXI, if_true, if_false]
    split_ifs <;> linarith
  by_cases hXI : X ∈ I
  · have hDb : (d X : ℤ) ≤ J.card := by
      have h := h2 X hXI
      rw [hd'] at h
      simp only [if_true, hXY, if_false] at h
      linarith
    by_cases hYJ : Y ∈ J
    · have hYI : Y ∉ I := fun h => disjoint_left.mp hIJ h hYJ
      simp only [hXJ, hXI, hYJ, hYI, if_true, if_false]
      linarith
    by_cases hYI : Y ∈ I
    · -- the parity case
      simp only [hXJ, hXI, hYJ, hYI, if_true, if_false]
      have hdj : ∀ j ∈ J, (d' j : ℤ) = d j := by
        intro j hj
        have hjX : j ≠ X := fun h => hXJ (h ▸ hj)
        have hjY : j ≠ Y := fun h => hYJ (h ▸ hj)
        rw [hd']; simp [hjX, hjY]
      have hcardIJ : I.card + J.card ≤ W.card := by
        rw [← card_union_of_disjoint hIJ]; exact card_le_card (union_subset hI hJ)
      have hj0lo := h3 j0 hj0
      rw [hdj j0 hj0] at hj0lo
      have hj0hi : (d j0 : ℤ) ≤ d X := by exact_mod_cast hmax j0 hj0W
      have hsum_eq : I.card + J.card = W.card := by
        have : (W.card : ℤ) ≤ I.card + J.card := by linarith
        omega
      have hUW : I ∪ J = W := by
        apply eq_of_subset_of_card_le (union_subset hI hJ)
        rw [card_union_of_disjoint hIJ]; omega
      have hdJ : ∀ j ∈ J, d j = J.card := by
        intro j hj
        have lo := h3 j hj
        rw [hdj j hj] at lo
        have hi : (d j : ℤ) ≤ d X := by exact_mod_cast hmax j (hJ hj)
        have : (d j : ℤ) = J.card := by
          have : (W.card : ℤ) = I.card + J.card := by exact_mod_cast hsum_eq.symm
          linarith
        exact_mod_cast this
      have hDX : d X = J.card := by
        have := hdJ j0 hj0
        have h1 : (d j0 : ℤ) ≤ d X := hj0hi
        have h2' : (d X : ℤ) ≤ J.card := hDb
        have : (d X : ℤ) = J.card := by
          have : (d j0 : ℤ) = J.card := by exact_mod_cast this
          linarith
        exact_mod_cast this
      -- sums
      have hsumJ : ∑ j ∈ J, d j = J.card * J.card := by
        rw [sum_congr rfl hdJ, sum_const, smul_eq_mul]
      have hsumW : ∑ v ∈ W, d v = ∑ i ∈ I, d i + ∑ j ∈ J, d j := by
        rw [← hUW, sum_union hIJ]
      have hpair : d X + d Y ≤ ∑ i ∈ I, d i := by
        rw [← sum_pair hXY]
        exact sum_le_sum_of_subset (insert_subset hXI (singleton_subset_iff.mpr hYI))
      have hsI2 : J.card + 2 ≤ ∑ i ∈ I, d i := by
        by_contra hlt
        have heq : ∑ i ∈ I, d i = J.card + 1 := by omega
        rw [hsumW, heq, hsumJ] at hev
        have h1 : Even (J.card * (J.card + 1)) := Nat.even_mul_succ_self _
        have h2 : J.card + 1 + J.card * J.card = J.card * (J.card + 1) + 1 := by ring
        rw [h2, Nat.even_add_one] at hev
        exact hev h1
      have hsJ' : ∑ j ∈ J, ((W.card : ℤ) - 1 - (d j : ℤ)) = J.card * (I.card - 1) := by
        rw [sum_congr rfl (fun j hj => by rw [hdJ j hj]), sum_const, nsmul_eq_mul]
        have : (W.card : ℤ) = I.card + J.card := by exact_mod_cast hsum_eq.symm
        rw [this]; ring
      rw [hsJ']
      have : ((J.card + 2 : ℕ) : ℤ) ≤ ∑ i ∈ I, (d i : ℤ) := by exact_mod_cast hsI2
      push_cast at this
      linarith
    · -- `Y` outside `I ∪ J`
      simp only [hXJ, hXI, hYJ, hYI, if_true, if_false]
      have hcard : I.card + J.card + 1 ≤ W.card := by
        have hYU : Y ∉ I ∪ J := by simp [hYI, hYJ]
        rw [← card_union_of_disjoint hIJ, ← card_insert_of_notMem hYU]
        exact card_le_card (insert_subset hY (union_subset hI hJ))
      have hIX : (d X : ℤ) ≤ ∑ i ∈ I, (d i : ℤ) :=
        single_le_sum (f := fun i => (d i : ℤ)) (fun i _ => by positivity) hXI
      have hJX : (J.card : ℤ) * ((W.card : ℤ) - 1 - d X) ≤
          ∑ j ∈ J, ((W.card : ℤ) - 1 - (d j : ℤ)) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun j hj => by
          have := hmax j (hJ hj); have : (d j : ℤ) ≤ d X := by exact_mod_cast this
          linarith
      have hc : (I.card : ℤ) + J.card + 1 ≤ W.card := by exact_mod_cast hcard
      have hb0 : (0 : ℤ) ≤ J.card := Int.natCast_nonneg _
      have m1 : (J.card : ℤ) * (I.card + J.card - d X) ≤ J.card * ((W.card : ℤ) - 1 - d X) :=
        mul_le_mul_of_nonneg_left (by linarith) hb0
      have m2 : (0 : ℤ) ≤ J.card * (J.card - d X) := mul_nonneg hb0 (by linarith)
      have hX1 : (1 : ℤ) ≤ d X := by
        have := hmin X hX; have : (d Y : ℤ) ≤ d X := by exact_mod_cast this
        have : (1 : ℤ) ≤ d Y := by exact_mod_cast hY1
        linarith
      nlinarith
  · -- `X` outside `I ∪ J`
    by_cases hYI : Y ∈ I
    · have hYJ : Y ∉ J := fun h => disjoint_left.mp hIJ hYI h
      simp only [hXJ, hXI, hYJ, hYI, if_true, if_false]
      have h := hC I hI (insert X J) (insert_subset hX hJ)
        (disjoint_insert_right.mpr ⟨hXI, hIJ⟩)
      rw [sum_insert hXJ, card_insert_of_notMem hXJ] at h
      push_cast at h
      have hlo := h3 j0 hj0
      have hj0X : (d j0 : ℤ) ≤ d X := by exact_mod_cast hmax j0 hj0W
      have := hd'le j0
      nlinarith
    · simp only [hXJ, hXI, hYI, if_false]
      split_ifs <;> linarith

/-! ## Even sum + ECC ⇒ realizable -/

theorem realize : ∀ (N : ℕ) (W : Finset α) (d : α → ℕ), W.card + ∑ v ∈ W, d v ≤ N →
    Even (∑ v ∈ W, d v) → ECC W d → ∃ E, Realizes W d E := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro W d hN hev hC
  have hbound : ∀ v ∈ W, d v + 1 ≤ W.card := by
    intro v hv
    have h := hC ∅ (empty_subset _) {v} (singleton_subset_iff.mpr hv) (disjoint_empty_left _)
    simp only [card_empty, Nat.cast_zero, zero_mul, sum_empty, sum_singleton, zero_add] at h
    omega
  -- a zero entry: delete it
  by_cases hz : ∃ w ∈ W, d w = 0
  · obtain ⟨w, hw, h0⟩ := hz
    have hW1 : 1 ≤ W.card := card_pos.mpr ⟨w, hw⟩
    have hse : ∑ v ∈ W.erase w, d v = ∑ v ∈ W, d v := sum_erase W h0
    obtain ⟨E', hE'⟩ := ih ((W.erase w).card + ∑ v ∈ W.erase w, d v)
      (by rw [card_erase_of_mem hw, hse]; omega) (W.erase w) d le_rfl (by rwa [hse])
      (ecc_erase hw h0 hC)
    exact ⟨_, realizes_of_erase hw h0 hE'⟩
  push_neg at hz
  by_cases hWe : W = ∅
  · subst hWe
    exact ⟨∅, by simp [Realizes]⟩
  obtain ⟨X, hX, hmax⟩ := exists_max_image W d (nonempty_iff_ne_empty.mpr hWe)
  have hWX : (W.erase X).Nonempty := by
    rw [← card_pos, card_erase_of_mem hX]
    have := hbound X hX; have := hz X hX; omega
  obtain ⟨Y, hYe, hmin'⟩ := exists_min_image (W.erase X) d hWX
  have hYW : Y ∈ W := mem_of_mem_erase hYe
  have hXY : X ≠ Y := fun h => by simp [h] at hYe
  have hmin : ∀ v ∈ W, d Y ≤ d v := by
    intro v hv
    by_cases hvX : v = X
    · subst hvX; exact hmax Y hYW
    · exact hmin' v (mem_erase.mpr ⟨hvX, hv⟩)
  have hX1 := hz X hX
  have hY1 := hz Y hYW
  set d' : α → ℕ := fun v => d v - (if v = X then 1 else 0) - (if v = Y then 1 else 0) with hd'def
  have hd' : ∀ v, (d' v : ℤ) =
      d v - ((if v = X then 1 else 0) + (if v = Y then 1 else 0)) := by
    intro v
    simp only [hd'def]
    by_cases hvX : v = X
    · subst hvX; simp only [if_true, hXY, if_false]; omega
    · by_cases hvY : v = Y
      · subst hvY; simp only [if_true, hvX, if_false]; omega
      · simp [hvX, hvY]
  have hsum' : (∑ v ∈ W, (d' v : ℤ)) = ∑ v ∈ W, (d v : ℤ) - 2 := by
    simp only [hd', sum_sub_distrib, sum_add_distrib, sum_ind, hX, hYW, if_true]
    ring
  have hsum'n : ∑ v ∈ W, d' v + 2 = ∑ v ∈ W, d v := by
    have : ((∑ v ∈ W, d' v + 2 : ℕ) : ℤ) = ((∑ v ∈ W, d v : ℕ) : ℤ) := by
      push_cast; rw [hsum']; ring
    exact_mod_cast this
  have hev' : Even (∑ v ∈ W, d' v) := by
    rw [← hsum'n, Nat.even_add] at hev
    exact hev.mpr even_two
  have hC' : ECC W d' := ecc_dec hX hYW hXY hmax hmin (by omega) hev hC d' hd'
  obtain ⟨E', hR'⟩ := ih (W.card + ∑ v ∈ W, d' v) (by omega) W d' le_rfl hev' hC'
  have hdeg' : ∀ v ∈ W, (deg W E' v : ℤ) = d v -
      ((if v = X then 1 else 0) + (if v = Y then 1 else 0)) := by
    intro v hv; rw [hR'.2 v hv, hd']
  by_cases hadj : s(X, Y) ∈ E'
  · -- one switch first (Isaak–West Lemma 2)
    obtain ⟨u, huW, huX, hXu⟩ : ∃ u ∈ W, u ≠ X ∧ s(X, u) ∉ E' := by
      by_contra hcon
      push_neg at hcon
      have hsub : W.erase X ⊆ W.filter (fun w => s(X, w) ∈ E') := by
        intro w hw
        obtain ⟨hwX, hw⟩ := mem_erase.mp hw
        exact mem_filter.mpr ⟨hw, hcon w hw hwX⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem hX] at h1
      have h2 := hdeg' X hX
      simp only [if_true, hXY, if_false] at h2
      have h3 := hbound X hX
      unfold deg at h2
      omega
    have huY : u ≠ Y := fun h => hXu (h ▸ hadj)
    obtain ⟨z, hzW, huz, hzY, hYz⟩ : ∃ z ∈ W, s(u, z) ∈ E' ∧ z ≠ Y ∧ s(Y, z) ∉ E' := by
      by_contra hcon
      push_neg at hcon
      have hsub : W.filter (fun w => s(u, w) ∈ E') ⊆
          insert Y ((W.filter (fun w => s(Y, w) ∈ E')).erase X) := by
        intro w hw
        obtain ⟨hwW, huw⟩ := mem_filter.mp hw
        by_cases hwY : w = Y
        · exact mem_insert.mpr (Or.inl hwY)
        · refine mem_insert.mpr (Or.inr (mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hwW, hcon w hwW huw hwY⟩⟩))
          rintro rfl
          exact hXu (by rwa [Sym2.eq_swap])
      have hXB : X ∈ W.filter (fun w => s(Y, w) ∈ E') :=
        mem_filter.mpr ⟨hX, by rwa [Sym2.eq_swap]⟩
      have h1 := card_le_card hsub
      have h2 := card_insert_le Y ((W.filter (fun w => s(Y, w) ∈ E')).erase X)
      rw [card_erase_of_mem hXB] at h2
      have hu := hdeg' u huW
      have hY := hdeg' Y hYW
      simp only [huX, huY, if_false, if_true, hXY.symm] at hu hY
      have hpos : 1 ≤ (W.filter (fun w => s(Y, w) ∈ E')).card := card_pos.mpr ⟨X, hXB⟩
      have hmu := hmin u huW
      unfold deg at hu hY
      omega
    have hzu : z ≠ u := by
      rintro rfl
      exact hR'.1 _ huz (Sym2.mk_isDiag_iff.mpr rfl)
    have hzX : z ≠ X := by
      rintro rfl
      exact hXu (by rwa [Sym2.eq_swap])
    have hYz' : Y ≠ z := fun h => hzY h.symm
    have hXu' : X ≠ u := fun h => huX h.symm
    have huz' : u ≠ z := fun h => hzu h.symm
    have hXu_er : s(X, u) ∉ E'.erase s(u, z) := fun h => hXu (mem_of_mem_erase h)
    have hYz_ne : s(Y, z) ≠ s(X, u) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hXY h1.symm
      · exact huY h1.symm
    have hYz_in : s(Y, z) ∉ insert s(X, u) (E'.erase s(u, z)) := by
      rw [mem_insert]
      rintro (h | h)
      · exact hYz_ne h
      · exact hYz (mem_of_mem_erase h)
    refine ⟨insert s(Y, z) (insert s(X, u) (E'.erase s(u, z))), ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact fun h => hYz' (Sym2.mk_isDiag_iff.mp h)
      rcases mem_insert.mp he with rfl | he
      · exact fun h => hXu' (Sym2.mk_isDiag_iff.mp h)
      exact hR'.1 e (mem_of_mem_erase he)
    · intro v hv
      have h := deg_insert W _ hYz' hYW hzW hYz_in v
      rw [deg_insert W _ hXu' hX huW hXu_er v, deg_erase W E' huz' huW hzW huz v,
        hdeg' v hv] at h
      have : (deg W (insert s(Y, z) (insert s(X, u) (E'.erase s(u, z)))) v : ℤ) = d v := by
        rw [h]; ring
      exact_mod_cast this
  · refine ⟨insert s(X, Y) E', ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact fun h => hXY (Sym2.mk_isDiag_iff.mp h)
      exact hR'.1 e he
    · intro v hv
      have h := deg_insert W E' hXY hX hYW hadj v
      rw [hdeg' v hv] at h
      have : (deg W (insert s(X, Y) E') v : ℤ) = d v := by rw [h]; ring
      exact_mod_cast this

/-! ## Erdős–Gallai inequalities ⇒ ECC (for a non-increasing list on `Fin n`) -/

lemma card_prefix {n k : ℕ} (hk : k ≤ n) :
    (univ.filter (fun i : Fin n => i.val < k)).card = k := by
  rw [← card_range k]
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro a _ b _ h; exact Fin.ext h
  · intro m hm
    have hm' : m < k := mem_range.mp hm
    exact ⟨⟨m, by omega⟩, by simpa using hm', rfl⟩

/-- For a non-increasing `h`, any `k` entries sum to at most the first `k`. -/
lemma sum_le_prefix {n : ℕ} (h : Fin n → ℕ) (hh : ∀ i j : Fin n, i ≤ j → h j ≤ h i)
    (J : Finset (Fin n)) :
    ∑ j ∈ J, h j ≤ ∑ i ∈ univ.filter (fun i : Fin n => i.val < J.card), h i := by
  set k := J.card with hk
  set P := univ.filter (fun i : Fin n => i.val < k) with hP
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · have : J = ∅ := card_eq_zero.mp hk0
    simp [this]
  have hkn : k ≤ n := by simpa using card_le_univ J
  have hPc : P.card = k := card_prefix hkn
  set c := h ⟨k - 1, by omega⟩ with hc
  have hJP : ∀ j ∈ J \ P, h j ≤ c := by
    intro j hj
    have hj' : ¬ j.val < k := by simpa [hP] using (mem_sdiff.mp hj).2
    exact hh _ _ (Fin.le_iff_val_le_val.mpr (by simp; omega))
  have hPJ : ∀ p ∈ P \ J, c ≤ h p := by
    intro p hp
    have hp' : p.val < k := by simpa [hP] using (mem_sdiff.mp hp).1
    exact hh _ _ (Fin.le_iff_val_le_val.mpr (by simp; omega))
  have hcard : (J \ P).card = (P \ J).card := by
    have h1 := card_sdiff_add_card_inter J P
    have h2 := card_sdiff_add_card_inter P J
    rw [inter_comm] at h2
    omega
  have e1 := sum_inter_add_sum_sdiff J P h
  have e2 := sum_inter_add_sum_sdiff P J h
  rw [inter_comm] at e2
  have l1 := sum_le_card_nsmul (J \ P) h c hJP
  have l2 := card_nsmul_le_sum (P \ J) h c hPJ
  rw [hcard] at l1
  rw [smul_eq_mul] at l1 l2
  linarith

lemma ecc_of_eg {n : ℕ} (d : Fin n → ℕ) (hs : B.Sorted n d) (hEG : B.EGCondition n d) :
    ECC (univ : Finset (Fin n)) d := by
  intro I _ J _ hIJ
  rcases Nat.eq_zero_or_pos J.card with hk0 | hk0
  · have : J = ∅ := card_eq_zero.mp hk0
    subst this
    simp only [card_empty, Nat.cast_zero, mul_zero, sum_empty, add_zero]
    exact sum_nonneg fun i _ => Int.natCast_nonneg _
  set k := J.card with hk
  have hkn : k ≤ n := by simpa using card_le_univ J
  set m : Fin n → ℕ := fun i => min (d i) k with hm
  have h1 := hEG.2 k hk0 hkn
  have h2 := sum_le_prefix (fun i => d i + m i)
    (fun i j hij => add_le_add (hs i j hij) (min_le_min_right _ (hs i j hij))) J
  simp only [sum_add_distrib] at h2
  have hPQ : ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), m i +
      ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), m i = ∑ i, m i := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < k)]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext i; simp [not_lt]
  have hJc : ∑ i ∈ Jᶜ, m i + ∑ i ∈ J, m i = ∑ i, m i := sum_compl_add_sum J m
  have hIc : I ⊆ Jᶜ := fun i hi => mem_compl.mpr (disjoint_left.mp hIJ hi)
  have hsd : ∑ i ∈ Jᶜ \ I, m i + ∑ i ∈ I, m i = ∑ i ∈ Jᶜ, m i := sum_sdiff hIc
  have hR : ∑ i ∈ Jᶜ \ I, m i ≤ (Jᶜ \ I).card * k := by
    have := sum_le_card_nsmul (Jᶜ \ I) m k (fun i _ => min_le_right _ _)
    simpa using this
  have hImd : ∑ i ∈ I, m i ≤ ∑ i ∈ I, d i := sum_le_sum fun i _ => min_le_left _ _
  have hcR : (Jᶜ \ I).card + I.card + k = n := by
    rw [card_sdiff_add_card_eq_card hIc, card_compl, Fintype.card_fin]; omega
  have hsJ : ∑ j ∈ J, (((univ : Finset (Fin n)).card : ℤ) - 1 - d j) =
      k * ((n : ℤ) - 1) - ∑ j ∈ J, (d j : ℤ) := by
    rw [card_univ, Fintype.card_fin, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hsJ]
  have hRz : ((Jᶜ \ I).card : ℤ) = n - I.card - k := by
    have : (((Jᶜ \ I).card + I.card + k : ℕ) : ℤ) = n := by exact_mod_cast hcR
    push_cast at this; linarith
  have hkk : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * (k - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hk0]; simp
  rw [← hk] at h2
  have hP := h2
  generalize (∑ i ∈ univ.filter (fun i : Fin n => i.val < k), d i) = A at h1 h2
  generalize (∑ i ∈ univ.filter (fun i : Fin n => i.val < k), m i) = Pm at h2 hPQ
  generalize (∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), m i) = Qm at h1 hPQ
  generalize (∑ i, m i) = T at hPQ hJc
  generalize (∑ i ∈ Jᶜ, m i) = Cm at hJc hsd
  generalize (∑ i ∈ J, m i) = Jm at h2 hJc
  generalize (∑ i ∈ Jᶜ \ I, m i) = Rm at hsd hR
  generalize (∑ i ∈ I, m i) = Im at hsd hImd
  have eJ : (∑ j ∈ J, (d j : ℤ)) = ((∑ j ∈ J, d j : ℕ) : ℤ) := by push_cast; rfl
  have eI : (∑ i ∈ I, (d i : ℤ)) = ((∑ i ∈ I, d i : ℕ) : ℤ) := by push_cast; rfl
  rw [eJ, eI]
  generalize (∑ j ∈ J, d j) = Jd at h2 ⊢
  generalize (∑ i ∈ I, d i) = Id at hImd ⊢
  generalize (Jᶜ \ I).card = r at hR hRz
  have hR' : (Rm : ℤ) ≤ r * k := by exact_mod_cast hR
  rw [hRz] at hR'
  have h1' : (A : ℤ) ≤ k * (k - 1) + Qm := by
    have : ((A : ℕ) : ℤ) ≤ ((k * (k - 1) + Qm : ℕ) : ℤ) := by exact_mod_cast h1
    rw [Nat.cast_add, hkk] at this; exact this
  have h2' : (Jd : ℤ) + Jm ≤ A + Pm := by exact_mod_cast h2
  have hPQ' : (Pm : ℤ) + Qm = T := by exact_mod_cast hPQ
  have hJc' : (Cm : ℤ) + Jm = T := by exact_mod_cast hJc
  have hsd' : (Rm : ℤ) + Im = Cm := by exact_mod_cast hsd
  have hImd' : (Im : ℤ) ≤ Id := by exact_mod_cast hImd
  nlinarith

end TuriMath.ErdosGallai.Suff
