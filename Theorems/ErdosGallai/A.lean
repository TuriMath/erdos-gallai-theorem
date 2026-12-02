import Mathlib

/-!
# Erdős–Gallai theorem: statement A (Noether)

Source (issue TuriMath/erdos-gallai-theorem#1, Wikipedia "Erdős–Gallai theorem", §Statement):

> A sequence of non-negative integers `d_1 ≥ ⋯ ≥ d_n` can be represented as the degree sequence
> of a finite simple graph on `n` vertices if and only if `d_1 + ⋯ + d_n` is even and
> `∑_{i=1}^{k} d_i ≤ k(k-1) + ∑_{i=k+1}^{n} min(d_i, k)` holds for every `k` in `1 ≤ k ≤ n`.
-/

namespace TuriMath.ErdosGallai.A

open Finset

/-- `d` (a sequence of length `n`, indexed `0, …, n-1`) is the degree sequence of a finite simple
graph on `n` vertices: there is a finite vertex type `V`, a simple graph `G` on it, and a labelling
`f : Fin n ≃ V` of its vertices as `v_1, …, v_n` with `deg (f i) = d i`. -/
def IsDegreeSequence {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (f : Fin n ≃ V),
    ∀ i : Fin n, G.degree (f i) = d i

/-- The Erdős–Gallai theorem.

Mapping from the source quote (source index `i ∈ {1,…,n}` is Lean index `i - 1 : Fin n`):
* "a sequence of non-negative integers `d_1, …, d_n`" — `n : ℕ` arbitrary (`n = 0` allowed),
  `d : Fin n → ℕ` (ℕ because the source says non-negative integers); source `d_i` is `d ⟨i-1⟩`.
* "`d_1 ≥ ⋯ ≥ d_n`" — hypothesis `Antitone d`.
* "can be represented as the degree sequence of a finite simple graph on `n` vertices" —
  `IsDegreeSequence d`: `SimpleGraph` (undirected, loopless, no multi-edges) on a `Fintype` vertex
  type in bijection with `Fin n` (so exactly `n` vertices), with Mathlib's `SimpleGraph.degree`.
* "if and only if" — `↔`.
* "`d_1 + ⋯ + d_n` is even" — `Even (∑ i, d i)`.
* "for every `k` in `1 ≤ k ≤ n`" — `∀ k : ℕ, 1 ≤ k → k ≤ n → …`.
* "`∑_{i=1}^{k} d_i`" — sum over Lean indices `i` with `i < k`.
* "`k(k-1)`" — `k * (k - 1)` in ℕ (no truncation issue since `k ≥ 1`).
* "`∑_{i=k+1}^{n} min(d_i, k)`" — sum over Lean indices `i` with `k ≤ i` of `min (d i) k`.
-/
def Statement : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ), Antitone d →
    (IsDegreeSequence d ↔
      (Even (∑ i, d i) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n →
          ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), d i ≤
            k * (k - 1) + ∑ i ∈ univ.filter (fun i : Fin n => k ≤ (i : ℕ)), min (d i) k))

/-! ## Sanity section

The only hypothesis is `Antitone d` (for each `n`, `d`). It can hold, and both sides of the `↔`
are satisfiable together: `n = 2`, `d = (1, 1)` (one edge) is antitone, realized by `⊤` on
`Fin 2`, and satisfies the parity and inequality conditions. A non-graphic antitone sequence
`(1, 0)` (odd sum) also shows the right side can fail. -/

example : Antitone (![1, 1] : Fin 2 → ℕ) := by
  intro i j _; fin_cases i <;> fin_cases j <;> simp

example : IsDegreeSequence (![1, 1] : Fin 2 → ℕ) := by
  refine ⟨Fin 2, inferInstance, ⊤, inferInstance, Equiv.refl _, ?_⟩
  intro i
  rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
  fin_cases i <;> rfl

example :
    Even (∑ i, (![1, 1] : Fin 2 → ℕ) i) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
        ∑ i ∈ univ.filter (fun i : Fin 2 => (i : ℕ) < k), (![1, 1] : Fin 2 → ℕ) i ≤
          k * (k - 1) + ∑ i ∈ univ.filter (fun i : Fin 2 => k ≤ (i : ℕ)),
            min ((![1, 1] : Fin 2 → ℕ) i) k := by
  refine ⟨by decide, ?_⟩
  intro k h1 h2
  interval_cases k <;> decide

example : Antitone (![1, 0] : Fin 2 → ℕ) ∧ ¬ Even (∑ i, (![1, 0] : Fin 2 → ℕ) i) := by
  refine ⟨?_, by decide⟩
  intro i j _; fin_cases i <;> fin_cases j <;> simp_all

end TuriMath.ErdosGallai.A
