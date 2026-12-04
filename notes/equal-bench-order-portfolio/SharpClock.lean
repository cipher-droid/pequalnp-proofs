import BipartiteGuarantee

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate

private def firstK {n : Nat} (k : Nat) : USet n := fun v => decide (v.val < k)

private def stage (n k : Nat) : State n :=
  ⟨false, empty, empty, firstK k, empty, empty, decide (n ≤ k)⟩

private theorem free_empty {n : Nat} (a : USet n) : unpainted a empty empty = without a := by
  funext v
  simp [unpainted, without, either, empty]

private theorem noEdges_available {n : Nat} (a : USet n) : available 0 a = without a := by
  have h : neighbors 0 a = empty := by
    funext v
    apply noVertex.mpr
    intro u
    simp [adj]
  funext v
  simp [available, h, without, either, empty]

private theorem next_one {n k : Nat} (hk : k < n) :
    either (firstK k : USet n) (least (without (firstK k))) = firstK (k+1) := by
  have singleton (v : Fin n) : least (without (firstK k)) v = true ↔ v.val = k := by
    rw [least_yes]
    simp only [firstK, without, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨lower, before⟩
      by_contra ne
      have hkv : k < v.val := by omega
      have bad := before (⟨k, hk⟩ : Fin n) hkv
      exact (Nat.lt_irrefl _) bad
    · intro e
      exact ⟨by omega, fun u h => by omega⟩
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [either_yes, singleton]
  simp only [firstK, decide_eq_true_eq]
  omega

private theorem cover_firstK {n : Nat} (k : Nat) :
    properCover 0 (firstK k : USet n) empty empty = decide (n ≤ k) := by
  have noConflict : someVertex (fun v : Fin n => someVertex (fun u : Fin n => adj 0 u.val v.val &&
      ((((firstK k : USet n) u && firstK k v) || (empty u && empty v)) || (empty u && empty v)))) = false := by
    apply noVertex.mpr
    intro v
    apply noVertex.mpr
    intro u
    simp [adj]
  unfold properCover
  rw [noConflict, free_empty]
  simp only [Bool.not_false, Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', noVertex, without, firstK, Bool.not_eq_false', decide_eq_true_eq]
  constructor
  · intro all
    by_contra bad
    have hk : k < n := Nat.lt_of_not_ge bad
    exact (Nat.lt_irrefl _) (all (⟨k, hk⟩ : Fin n))
  · intro le v
    exact v.isLt.trans_le le

private theorem stage_next {n k : Nat} (hk : k < n) : branchStep 0 (stage n k) = stage n (k+1) := by
  have free : someVertex (without (firstK k : USet n)) = true :=
    someVertex_true.mpr ⟨⟨k, hk⟩, by simp [without, firstK]⟩
  simp only [branchStep, stage, decide_eq_false (Nat.not_le_of_lt hk), free_empty, noEdges_available,
    free, Bool.false_eq_true, Bool.not_false, Bool.true_or, Bool.true_and, Bool.or_false, Bool.not_true,
    Bool.false_and, ite_true, ite_false, next_one hk, cover_firstK]

private theorem at_stage (n : Nat) (positive : 0 < n) (k : Nat) (bound : k ≤ n) :
    branchSteps 0 k (start n) = stage n k := by
  induction k with
  | zero =>
    simp [branchSteps, start, stage, Nat.not_le_of_lt positive]
    funext v
    simp [firstK, empty]
  | succ k ih =>
    rw [show k+1 = k + 1 by rfl, branchSteps_add, ih (by omega)]
    exact stage_next (by omega)

-- The edgeless graph is bipartite and needs all n rounds, so the upper bound is sharp.
theorem edgeless_earlier_rejects {n k : Nat} (early : k < n) : clockAnswer n 0 k = false := by
  have positive : 0 < n := by omega
  rw [clockAnswer_eq_branch 0 k positive, at_stage n positive k (Nat.le_of_lt early)]
  simp [stage, Nat.not_le_of_lt early]

end EqualBench.VertexRound
