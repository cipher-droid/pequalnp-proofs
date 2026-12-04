import PendantRetryReset
import LowerTransfer

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio PendantRetry

/-- At clock `n*k`, precisely the seeds with labels below `k` have retired. -/
theorem pendant_resets {n k : Nat} (hn : 4 ≤ n) (pos : 1 ≤ k) (limit : k ≤ n) :
    branchSteps (pendantMask n) (n*k) (start n) = resetState n k := by
  induction k, pos using Nat.le_induction with
  | base =>
    have prefixOne : triedPrefix n 1 = hub n := by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp only [triedPrefix, hub, decide_eq_true_eq]
      omega
    simpa [resetState, retryState, prefixOne] using pendant_first_reset hn
  | succ k pos ih =>
    rw [Nat.mul_succ, branchSteps_add, ih (by omega)]
    exact retry_reset hn (by omega) (by omega)

private theorem last_clock_split {n : Nat} (hn : 4 ≤ n) : n^2 - 1 = n*(n-1) + (n-1) := by
  have eq : n * (n-1) + n = n*n := calc
    _ = n*((n-1)+1) := (Nat.mul_succ n (n-1)).symm
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [Nat.pow_two]
  omega

/-- The last seed retires in the transition at clock `n²`. -/
theorem pendant_last_seed_changes {n : Nat} (hn : 4 ≤ n) :
    (branchSteps (pendantMask n) (n^2) (start n)).tried ≠
      (branchSteps (pendantMask n) (n^2-1) (start n)).tried := by
  obtain ⟨r,stage⟩ := retry_before_reset (k := n-1) hn (by omega) (by omega)
  rw [last_clock_split hn, branchSteps_add, pendant_resets hn (by omega) (by omega), stage]
  rw [Nat.pow_two, pendant_resets hn (by omega) (le_refl n)]
  intro same
  let last : Fin n := ⟨n-1, by omega⟩
  have witness := congrFun same last
  change triedPrefix n n last = triedPrefix n (n-1) last at witness
  simp [triedPrefix, last, show n-1 < n by omega] at witness

private theorem branch_stays {n m k : Nat} (fixed : branchSteps m (k+1) (start n) = branchSteps m k (start n))
    {j : Nat} (later : k ≤ j) : branchSteps m j (start n) = branchSteps m k (start n) := by
  rw [branchSteps_add] at fixed
  induction j, later using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [branchSteps_add, ih, fixed]

/-- The seven carried fields first stabilize at `n²` on the pendant family. -/
theorem pendant_projected_first_fixed {n : Nat} (hn : 4 ≤ n) :
    branchSteps (pendantMask n) (n^2+1) (start n) = branchSteps (pendantMask n) (n^2) (start n) ∧
    ∀ t < n^2, branchSteps (pendantMask n) (t+1) (start n) ≠ branchSteps (pendantMask n) t (start n) := by
  refine ⟨branch_convergence_next (pendantMask n) (n^2) (by omega) (le_refl _), ?_⟩
  intro t early fixed
  have prev := branch_stays fixed (show t ≤ n^2 - 1 by omega)
  have now := branch_stays fixed (show t ≤ n^2 by omega)
  exact pendant_last_seed_changes hn (congrArg State.tried (now.trans prev.symm))

/-- The full list of 120 relations first stabilizes at `n²+1` on the pendant family. -/
theorem pendant_literal_first_fixed {n : Nat} (hn : 4 ≤ n) :
    literalState n (pendantMask n) (n^2+2) = literalState n (pendantMask n) (n^2+1) ∧
    ∀ t < n^2+1, literalState n (pendantMask n) (t+1) ≠ literalState n (pendantMask n) t := by
  have pos : 0 < n := by omega
  have powerPos : 0 < n^2 := by rw [Nat.pow_two]; exact Nat.mul_pos pos pos
  have clock : n^2-1+1 = n^2 := Nat.sub_add_cancel powerPos
  refine ⟨literal_convergence (pendantMask n) (n^2+1) pos (le_refl _), ?_⟩
  intro t early
  apply no_literal_fixed_before_tried_change (t := n^2-1) pos
  · rw [clock]
    exact pendant_last_seed_changes hn
  · omega

end EqualBench.VertexRound
