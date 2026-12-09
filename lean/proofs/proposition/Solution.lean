/- Copyright 2026 The Omega Institute. Licensed under Apache-2.0. -/
import Target
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The finite witnesses and polynomial argument are adapted from TrureTuring's
`OboudiStarlikeOrderRefutation.lean` at
`e1232e1d7d19b06c360ba2a2ced25cdf56be908e` (Apache-2.0).
The arm proofs also check the center edges in the bijections for the corrected target.
-/

open Finset OboudiStarlikeOrder Polynomial SimpleGraph
open scoped Polynomial

private def a : Fin 3 → ℕ := ![6, 3, 3]
private def b : Fin 3 → ℕ := ![5, 5, 2]

/-- The nonzero labels have one parent with smaller label. Vertex zero is the root. -/
private def graph (parent : Fin 10 → Fin 10) : SimpleGraph (Fin 10) where
  Adj u v := (u < v ∧ parent v = u) ∨ (v < u ∧ parent u = v)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => (lt_irrefl _ h.1)) (fun h => (lt_irrefl _ h.1))⟩

private instance graphDecidable (parent : Fin 10 → Fin 10) : DecidableRel (graph parent).Adj :=
  fun u v => inferInstanceAs (Decidable ((u < v ∧ parent v = u) ∨ (v < u ∧ parent u = v)))

private def parentA : Fin 10 → Fin 10 := ![0, 0, 1, 2, 3, 4, 0, 6, 0, 8]
private def parentB : Fin 10 → Fin 10 := ![0, 0, 1, 2, 3, 0, 5, 6, 7, 0]

private theorem connected_graph (parent : Fin 10 → Fin 10)
    (hparent : ∀ v, v ≠ 0 → parent v < v) : (graph parent).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, fun v => Reachable.symm ?_⟩
  generalize h : v.val = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    by_cases hv : v = 0
    · subst v
      exact Reachable.rfl
    · have hp := hparent v hv
      have he : (graph parent).Adj v (parent v) := Or.inr ⟨hp, rfl⟩
      exact he.reachable.trans (ih _ (h ▸ hp) _ rfl)

private theorem treeA : (graph parentA).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected_graph parentA (by decide), ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  decide

private theorem treeB : (graph parentB).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected_graph parentB (by decide), ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  decide

private def labelA : Option (ArmVertex a) → Fin 10
  | none => 0
  | some ⟨i, j⟩ => (![1, 6, 8] : Fin 3 → Fin 10) i + Fin.ofNat 10 j.val

private def labelB : Option (ArmVertex b) → Fin 10
  | none => 0
  | some ⟨i, j⟩ => (![1, 5, 9] : Fin 3 → Fin 10) i + Fin.ofNat 10 j.val

private theorem armsA : HasArms (graph parentA) a := by
  have hb : Function.Bijective labelA :=
    ⟨by decide, by decide⟩
  refine ⟨Equiv.ofBijective labelA hb, ?_, ?_, ?_⟩
  · change (graph parentA).degree 0 = 3
    decide
  · change ∀ u v : ArmVertex a, (graph parentA).Adj (labelA (some u)) (labelA (some v)) ↔ _
    decide
  · change ∀ u : ArmVertex a, (graph parentA).Adj 0 (labelA (some u)) ↔ _
    decide

private theorem armsB : HasArms (graph parentB) b := by
  have hb : Function.Bijective labelB :=
    ⟨by decide, by decide⟩
  refine ⟨Equiv.ofBijective labelB hb, ?_, ?_, ?_⟩
  · change (graph parentB).degree 0 = 3
    decide
  · change ∀ u v : ArmVertex b, (graph parentB).Adj (labelB (some u)) (labelB (some v)) ↔ _
    decide
  · change ∀ u : ArmVertex b, (graph parentB).Adj 0 (labelB (some u)) ↔ _
    decide

private theorem maxDegreeA : (graph parentA).maxDegree = 3 := by decide
private theorem maxDegreeB : (graph parentB).maxDegree = 3 := by decide

private def coefficientsA : Fin 11 → ℕ := ![1, 10, 36, 57, 38, 7, 0, 0, 0, 0, 0]
private def coefficientsB : Fin 11 → ℕ := ![1, 10, 36, 57, 39, 10, 0, 0, 0, 0, 0]

/-- Enumerate only subsets of the required size and test each possible parent edge. -/
private theorem indepSetFinset_graph (parent : Fin 10 → Fin 10) (r : ℕ) :
    (graph parent).indepSetFinset r =
      ((univ : Finset (Fin 10)).powersetCard r).filter
        (fun s => ∀ v ∈ s, parent v < v → parent v ∉ s) := by
  ext s
  rw [mem_indepSetFinset_iff, mem_filter, mem_powersetCard]
  constructor
  · intro hs
    refine ⟨⟨subset_univ _, hs.card_eq⟩, ?_⟩
    intro v hv hlt hp
    have hadj : (graph parent).Adj (parent v) v := Or.inl ⟨hlt, rfl⟩
    exact hs.isIndepSet hp hv (ne_of_lt hlt) hadj
  · rintro ⟨⟨_, hcard⟩, hs⟩
    refine ⟨?_, hcard⟩
    intro u hu v hv _ hadj
    change (u < v ∧ parent v = u) ∨ (v < u ∧ parent u = v) at hadj
    rcases hadj with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
    · exact hs v hv hlt hu
    · exact hs u hu hlt hv

private theorem countsA : ∀ r : Fin 11,
    ((graph parentA).indepSetFinset r.val).card = coefficientsA r := by
  intro r
  rw [indepSetFinset_graph]
  fin_cases r <;> decide +kernel

private theorem countsB : ∀ r : Fin 11,
    ((graph parentB).indepSetFinset r.val).card = coefficientsB r := by
  intro r
  rw [indepSetFinset_graph]
  fin_cases r <;> decide +kernel

private theorem eval_independencePolynomial {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x : ℝ) :
    (independencePolynomial G).eval x =
      ∑ r ∈ range (n + 1), ((G.indepSetFinset r).card : ℝ) * x ^ r := by
  simp [independencePolynomial, eval_finsetSum]

private theorem evalA (x : ℝ) : (independencePolynomial (graph parentA)).eval x =
    1 + 10*x + 36*x^2 + 57*x^3 + 38*x^4 + 7*x^5 := by
  rw [eval_independencePolynomial, ← Fin.sum_univ_eq_sum_range]
  simp only [countsA, Fin.sum_univ_succ, Fin.val_zero, coefficientsA, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num
  ring

private theorem evalB (x : ℝ) : (independencePolynomial (graph parentB)).eval x =
    1 + 10*x + 36*x^2 + 57*x^3 + 39*x^4 + 10*x^5 := by
  rw [eval_independencePolynomial, ← Fin.sum_univ_eq_sum_range]
  simp only [countsB, Fin.sum_univ_succ, Fin.val_zero, coefficientsB, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num
  ring

private theorem evalB_pos (x : ℝ) (hx : -(1 / 32 : ℝ) ≤ x) :
    0 < (independencePolynomial (graph parentB)).eval x := by
  rw [evalB]
  have h₁ : 0 < 1 + 10*x := by linarith
  have h₂ : 0 ≤ 39 + 10*x := by linarith
  have h₃ : 0 ≤ 36 + 57*x := by linarith
  have h₄ := sq_nonneg x
  have h₅ := mul_nonneg h₄ (add_nonneg h₃ (mul_nonneg h₄ h₂))
  nlinarith only [h₁, h₅]

private theorem greatestRootB :
    ∃ ξ : ℝ, IsGreatest {x | (independencePolynomial (graph parentB)).eval x = 0} ξ := by
  classical
  let p := independencePolynomial (graph parentB)
  have hpos : 0 < p.eval 0 := evalB_pos 0 (by norm_num)
  have hneg : p.eval (-1) < 0 := by
    dsimp only [p]
    rw [evalB]
    norm_num
  have hp : p ≠ 0 := by
    intro h
    rw [h, eval_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num)
    p.continuous.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hneg.le, hpos.le⟩)
  have hmem (x : ℝ) : x ∈ p.roots.toFinset ↔ p.eval x = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    rfl
  have hnonempty : p.roots.toFinset.Nonempty := ⟨r, (hmem r).mpr hr⟩
  obtain ⟨hm, hle⟩ := Finset.isGreatest_max' p.roots.toFinset hnonempty
  exact ⟨_, (hmem _).mp hm, fun x hx => hle ((hmem x).mpr hx)⟩

private theorem difference (x : ℝ) :
    (independencePolynomial (graph parentB)).eval x -
      (independencePolynomial (graph parentA)).eval x = x^4 * (1 + 3*x) := by
  rw [evalA, evalB]
  ring

/-- The ten-vertex counterexample refutes the endpoint-attached target. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hlex : LexGreater a b := by
    refine ⟨0, by decide, fun j hj => ?_⟩
    exact (Fin.not_lt_zero j hj).elim
  have ha : (fun u v => Classical.propDecidable ((graph parentA).Adj u v)) =
      graphDecidable parentA := Subsingleton.elim _ _
  have hb : (fun u v => Classical.propDecidable ((graph parentB).Adj u v)) =
      graphDecidable parentB := Subsingleton.elim _ _
  have hclaim := h 10 3 a b (graph parentA) (graph parentB)
  rw [ha, hb] at hclaim
  have hordered : GraphGreater (graph parentB) (graph parentA) :=
    (hclaim (by decide) (by decide) (by decide) (by decide)
      treeA treeB maxDegreeA maxDegreeB armsA armsB).mp hlex
  obtain ⟨root, hroot⟩ := greatestRootB
  obtain ⟨_, ξ, hξ, hle⟩ := hordered
  have hre : root = ξ := le_antisymm (hξ.2 hroot.1) (hroot.2 hξ.1)
  have hbound : root < -(1 / 32 : ℝ) := by
    by_contra! hn
    exact (ne_of_gt (evalB_pos root hn)) hroot.1
  have hc := hle (-(1 / 32 : ℝ)) ⟨hre ▸ hbound.le, by norm_num⟩
  have hd := difference (-(1 / 32 : ℝ))
  norm_num at hd
  linarith
