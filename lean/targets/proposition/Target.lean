import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Topology.Algebra.Polynomial

open Finset Polynomial SimpleGraph
open scoped Polynomial

/-- A vertex on arm `i`, whose path after center deletion has `a i - 1` vertices. -/
abbrev OboudiStarlikeOrder.ArmVertex {k : ℕ} (a : Fin k → ℕ) :=
  Σ i : Fin k, Fin (a i - 1)

/-- The center has degree `k` and joins exactly the initial vertex of each arm.
The other edges are consecutive steps within an arm. -/
def OboudiStarlikeOrder.HasArms {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (a : Fin k → ℕ) : Prop :=
  ∃ label : Option (ArmVertex a) ≃ Fin n,
    G.degree (label none) = k ∧
    (∀ u v : ArmVertex a,
      G.Adj (label (some u)) (label (some v)) ↔
        u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∧
    (∀ u : ArmVertex a, G.Adj (label none) (label (some u)) ↔ u.2.val = 0)

def OboudiStarlikeOrder.LexGreater {k : ℕ} (a b : Fin k → ℕ) : Prop :=
  ∃ i, b i < a i ∧ ∀ j, j < i → a j = b j

noncomputable def OboudiStarlikeOrder.independencePolynomial {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ[X] :=
  ∑ r ∈ range (n + 1), C ((G.indepSetFinset r).card : ℝ) * X ^ r

/-- Strict graph order with the interval starting at the greatest real root for `G`. -/
def OboudiStarlikeOrder.GraphGreater {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  independencePolynomial G ≠ independencePolynomial H ∧
    ∃ ξ : ℝ, IsGreatest {x | (independencePolynomial G).eval x = 0} ξ ∧
      ∀ x ∈ Set.Icc ξ 0, (independencePolynomial G).eval x ≤ (independencePolynomial H).eval x

open OboudiStarlikeOrder

/-- Oboudi, arXiv:1303.3222v1, §6, Conjecture 3. -/
def wishpool_target_prop : Prop := by
  classical
  exact ∀ (n k : ℕ) (a b : Fin k → ℕ) (G H : SimpleGraph (Fin n)),
    Antitone a → Antitone b → (∀ i, 2 ≤ a i) → (∀ i, 2 ≤ b i) →
    G.IsTree → H.IsTree → G.maxDegree = k → H.maxDegree = k →
    HasArms G a → HasArms H b →
    (LexGreater a b ↔ GraphGreater H G)
