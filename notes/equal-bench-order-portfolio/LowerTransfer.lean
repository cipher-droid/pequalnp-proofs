import LiteralConvergence

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio
open EqualBench.OrderPortfolio.Witness (getRel_round_at)

private theorem iter_next (n m : Nat) (k : Nat) (raw : List Nat) :
    iter n 2 m candidate (k+1) raw = round n 2 m candidate (iter n 2 m candidate k raw) := by
  induction k generalizing raw with
  | zero => rfl
  | succ k ih =>
    change iter n 2 m candidate (k+1) (round n 2 m candidate raw) =
      round n 2 m candidate (iter n 2 m candidate k (round n 2 m candidate raw))
    exact ih _

theorem literalState_next (n m k : Nat) :
    literalState n m (k+1) = round n 2 m candidate (literalState n m k) :=
  iter_next n m k _

private theorem literalState_matches (n m k : Nat) :
    Matches (literalState n m k) (branchSteps m k (start n)) := by
  rw [← steps_eq_branch]
  exact iter_matches k (start_matches n)

/-- The fourth literal rule is the previous round's tried-seed register. -/
theorem previous_tried_register (n m k : Nat) :
    getRel (literalState n m (k+1)) 4 = getRel (literalState n m k) 86 := by
  rw [literalState_next, getRel_round_at n 2 m candidate (literalState n m k) 4 (.prev 86)
    (by decide) (by rfl) (by intros; rfl)]
  rfl

/-- A change to the tried set forces a change to the full list one round later. -/
theorem literal_changes_after_tried {n m t : Nat} (pos : 0 < n)
    (different : (branchSteps m (t+1) (start n)).tried ≠ (branchSteps m t (start n)).tried) :
    literalState n m (t+2) ≠ literalState n m (t+1) := by
  intro same
  have copied := congrArg (fun raw => getRel raw 4) same
  change getRel (literalState n m (t+1+1)) 4 = getRel (literalState n m (t+1)) 4 at copied
  rw [previous_tried_register, previous_tried_register] at copied
  have u := (literalState_matches n m (t+1)).tried
  have v := (literalState_matches n m t).tried
  apply different
  funext x
  let y : Fin n := ⟨0,pos⟩
  exact (u.cell x y).symm.trans ((congrArg (fun data : Nat => data.testBit (index x y)) copied).trans (v.cell x y))

theorem stays_after_equal {n m k : Nat} (fixed : literalState n m (k+1) = literalState n m k)
    {j : Nat} (later : k ≤ j) : literalState n m j = literalState n m k := by
  induction j, later using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [literalState_next, ih, ← literalState_next, fixed]

/-- Turning one late change into a lower bound at every preceding clock. -/
theorem no_literal_fixed_before_tried_change {n m t : Nat} (pos : 0 < n)
    (different : (branchSteps m (t+1) (start n)).tried ≠ (branchSteps m t (start n)).tried)
    {k : Nat} (early : k ≤ t+1) : literalState n m (k+1) ≠ literalState n m k := by
  intro fixed
  have first := stays_after_equal fixed early
  have after := stays_after_equal fixed (show k ≤ t+2 by omega)
  exact literal_changes_after_tried pos different (after.trans first.symm)

private def lastK4 : Fin 4 := ⟨3, by decide⟩

private theorem k4_seed_transition :
    (branchSteps 63 15 (start 4)).tried lastK4 = false ∧
      (branchSteps 63 16 (start 4)).tried lastK4 = true := by decide +kernel

/-- The full literal run on K4 first stabilizes at round 17. -/
theorem k4_literal_first_fixed : literalState 4 63 18 = literalState 4 63 17 ∧
    ∀ k < 17, literalState 4 63 (k+1) ≠ literalState 4 63 k := by
  refine ⟨literal_convergence 63 17 (by decide) (by decide), ?_⟩
  intro k early
  apply no_literal_fixed_before_tried_change (t := 15) (by decide) ?_ (by omega)
  intro same
  have witness := congrFun same lastK4
  rw [k4_seed_transition.1, k4_seed_transition.2] at witness
  contradiction

end EqualBench.VertexRound
