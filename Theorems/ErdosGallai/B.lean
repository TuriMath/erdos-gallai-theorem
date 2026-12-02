import Mathlib

/-!
# Erdős–Gallai theorem — statement B (Gauss, blind formalizer)

Source (Wikipedia, "Erdős–Gallai theorem", §Statement; Erdős–Gallai 1960):
> A sequence of non-negative integers d₁ ≥ ⋯ ≥ dₙ can be represented as the degree sequence of a
> finite simple graph on n vertices if and only if d₁ + ⋯ + dₙ is even and
> ∑_{i=1}^{k} dᵢ ≤ k(k-1) + ∑_{i=k+1}^{n} min(dᵢ, k) holds for every k in 1 ≤ k ≤ n.

This file uses an elementary phrasing: a simple graph on the vertices `Fin n` is a Boolean
adjacency matrix that is symmetric and has `false` on the diagonal; the degree of `i` is the
number of `j` with `adj i j = true`.

Mapping, source → Lean (indices are shifted by one: source `dᵢ` is Lean `d ⟨i-1, _⟩`):
* "a sequence of non-negative integers d₁, …, dₙ"        → `n : ℕ`, `d : Fin n → ℕ` (any `n`, `n = 0` allowed)
* "d₁ ≥ ⋯ ≥ dₙ"                                          → `Sorted n d`: `i ≤ j → d j ≤ d i`
* "finite simple graph on n vertices"                    → `adj : Fin n → Fin n → Bool`, symmetric, irreflexive
                                                            (`IsSimpleGraph`); vertices are exactly `Fin n`
* "represented as the degree sequence" (vertex vᵢ has degree dᵢ)
                                                          → `∀ i, deg adj i = d i` (`IsGraphic`)
* "d₁ + ⋯ + dₙ is even"                                  → `Even (∑ i, d i)`
* "∑_{i=1}^{k} dᵢ"                                       → `∑ i with i.val < k, d i`
* "k(k-1)"                                               → `k * (k - 1)` (ℕ; `k ≥ 1` so no truncation)
* "∑_{i=k+1}^{n} min(dᵢ, k)"                             → `∑ i with k ≤ i.val, min (d i) k`
* "for every k in 1 ≤ k ≤ n"                             → `∀ k, 1 ≤ k → k ≤ n → …`
* "if and only if"                                       → `↔`, under the sortedness hypothesis
-/

namespace TuriMath.ErdosGallai.B

open Finset

/-- `d` is non-increasing: d₁ ≥ d₂ ≥ ⋯ ≥ dₙ. -/
def Sorted (n : ℕ) (d : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, i ≤ j → d j ≤ d i

/-- A Boolean adjacency matrix on `Fin n` is a simple graph: undirected and loopless
(multiple edges are impossible in a 0/1 matrix). -/
def IsSimpleGraph (n : ℕ) (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ i j, adj i j = adj j i) ∧ (∀ i, adj i i = false)

/-- Degree of vertex `i`: the number of neighbours `j`. -/
def deg {n : ℕ} (adj : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (univ.filter (fun j => adj i j = true)).card

/-- `d` is the degree sequence of some simple graph on `n` vertices, vertex `i` having degree `d i`. -/
def IsGraphic (n : ℕ) (d : Fin n → ℕ) : Prop :=
  ∃ adj : Fin n → Fin n → Bool, IsSimpleGraph n adj ∧ ∀ i, deg adj i = d i

/-- The Erdős–Gallai condition: even sum, and the inequality for every `1 ≤ k ≤ n`. -/
def EGCondition (n : ℕ) (d : Fin n → ℕ) : Prop :=
  Even (∑ i, d i) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), d i ≤
        k * (k - 1) + ∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), min (d i) k

/-- **Erdős–Gallai.** A non-increasing sequence of naturals is graphic iff the condition holds. -/
def Statement : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ), Sorted n d → (IsGraphic n d ↔ EGCondition n d)

/-! ## Sanity section -/

instance (n : ℕ) (d : Fin n → ℕ) : Decidable (Sorted n d) := by
  unfold Sorted; infer_instance

instance (n : ℕ) (d : Fin n → ℕ) : Decidable (EGCondition n d) := by
  unfold EGCondition; infer_instance

instance (n : ℕ) (adj : Fin n → Fin n → Bool) : Decidable (IsSimpleGraph n adj) := by
  unfold IsSimpleGraph; infer_instance

/-- The triangle: adjacency is `i ≠ j` on `Fin 3`. -/
def triangle : Fin 3 → Fin 3 → Bool := fun i j => decide (i ≠ j)

/-- Hypotheses hold together: (2,2,2) is sorted, and the triangle realizes it. -/
example : Sorted 3 ![2, 2, 2] ∧ IsGraphic 3 ![2, 2, 2] :=
  ⟨by decide, triangle, by decide, by decide⟩

/-- For (2,2,2) the condition holds: sum 6 is even; k=1: 2 ≤ 0+1+1; k=2: 4 ≤ 2+2; k=3: 6 ≤ 6+0. -/
example : EGCondition 3 ![2, 2, 2] := by decide

/-- The empty sequence (n = 0) is sorted, graphic (empty graph) and satisfies the condition. -/
example : Sorted 0 ![] ∧ IsGraphic 0 ![] ∧ EGCondition 0 ![] :=
  ⟨by decide, ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩, by decide⟩

/-- A path on 3 vertices realizes (2,1,1): the centre is vertex 0. -/
example : Sorted 3 ![2, 1, 1] ∧ IsGraphic 3 ![2, 1, 1] ∧ EGCondition 3 ![2, 1, 1] :=
  ⟨by decide, ⟨fun i j => decide (i ≠ j ∧ (i = 0 ∨ j = 0)), by decide, by decide⟩, by decide⟩

/-- (2,2,0) has even sum but fails k = 1: 2 ≤ 0 + min(2,1) + min(0,1) = 1 is false.
Indeed no simple graph realizes it (two vertices can share only one edge). -/
example : ¬ EGCondition 3 ![2, 2, 0] := by decide

/-- (3,3,3,1) has even sum 10 but fails k = 2: 6 ≤ 2 + min(3,2) + min(1,2) = 5 is false. -/
example : ¬ EGCondition 4 ![3, 3, 3, 1] := by decide

/-- (1,1,1) fails parity: the sum 3 is odd. -/
example : ¬ EGCondition 3 ![1, 1, 1] := by decide

/-- Non-graphic check by case split on the six relevant matrix entries:
(2,2,0) is not graphic, agreeing with the condition above. -/
example : ¬ IsGraphic 3 ![2, 2, 0] := by
  rintro ⟨adj, ⟨hsymm, hloop⟩, hdeg⟩
  have h0 := hdeg 0
  have h2 := hdeg 2
  simp only [deg, Finset.card_filter, Fin.sum_univ_three] at h0 h2
  have hsymm20 := hsymm 2 0
  have hloop0 := hloop 0
  have hloop2 := hloop 2
  revert h0 h2 hsymm20 hloop0 hloop2
  cases adj 0 0 <;> cases adj 0 1 <;> cases adj 0 2 <;> cases adj 2 0 <;> cases adj 2 1 <;>
    cases adj 2 2 <;> simp

end TuriMath.ErdosGallai.B
