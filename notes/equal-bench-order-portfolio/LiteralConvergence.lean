import Convergence

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio

private def prevIndices (rules : List Rule) : List Nat :=
  rules.filterMap fun r => match r with | .prev i => some i | _ => none

private theorem prev_candidate : prevIndices candidate = [120,79,83,86,93,96,99] := rfl

private theorem fold_prev_eq (n r m : Nat) (rules : List Rule) (a b cur : List Nat)
    (agree : ∀ i ∈ prevIndices rules, getRel a i = getRel b i) :
    rules.foldl (fun s rl => s ++ [evalRule n r m a s rl]) cur =
      rules.foldl (fun s rl => s ++ [evalRule n r m b s rl]) cur := by
  induction rules generalizing cur with
  | nil => rfl
  | cons head tail ih =>
    have same : evalRule n r m a cur head = evalRule n r m b cur head := by
      cases head <;> try rfl
      case prev i => exact agree i (by simp [prevIndices])
    simp only [List.foldl_cons, same]
    apply ih
    intro i hi
    apply agree i
    cases head <;> simp [prevIndices] at hi ⊢ <;> first | exact hi | exact Or.inr hi

private theorem fits_unique {n a b : Nat} (pos : 0 < n) {r : Rel n}
    (ha : Fits a r) (hb : Fits b r) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases small : t < n^2
  · have divBound : t / n < n := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [Nat.pow_two] using small)
    let x : Fin n := ⟨t % n, Nat.mod_lt t pos⟩
    let y : Fin n := ⟨t / n, divBound⟩
    have digit : index x y = t := Nat.mod_add_div t n
    rw [← digit, ha.cell, hb.cell]
  · rw [ha.high t (Nat.le_of_not_lt small), hb.high t (Nat.le_of_not_lt small)]

private theorem round_of_matches {n m : Nat} (pos : 0 < n) {s : State n} {a b : List Nat}
    (ha : Matches a s) (hb : Matches b s) : round n 2 m candidate a = round n 2 m candidate b := by
  exact fold_prev_eq n 2 m candidate a b [] (by
    intro i hi
    rw [prev_candidate] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h | h | h | h | h <;> subst i
    · exact fits_unique pos ha.accepted hb.accepted
    · exact fits_unique pos ha.triedBase hb.triedBase
    · exact fits_unique pos ha.base hb.base
    · exact fits_unique pos ha.tried hb.tried
    · exact fits_unique pos ha.first hb.first
    · exact fits_unique pos ha.second hb.second
    · exact fits_unique pos ha.third hb.third)

private theorem iter_succ_right (n r m : Nat) (rules : List Rule) (k : Nat) (raw : List Nat) :
    iter n r m rules (k + 1) raw = round n r m rules (iter n r m rules k raw) := by
  induction k generalizing raw with
  | zero => rfl
  | succ k ih =>
    change iter n r m rules (k + 1) (round n r m rules raw) =
      round n r m rules (iter n r m rules k (round n r m rules raw))
    exact ih _

/-- The original 120 packed relations, starting with the literal all-zero list. -/
def literalState (n m k : Nat) : List Nat :=
  iter n 2 m candidate k (candidate.map fun _ => 0)

private theorem literal_next (n m k : Nat) :
    literalState n m (k+1) = round n 2 m candidate (literalState n m k) := by
  exact iter_succ_right n 2 m candidate k _

private theorem literal_matches (n m k : Nat) :
    Matches (literalState n m k) (branchSteps m k (start n)) := by
  rw [← steps_eq_branch]
  exact iter_matches k (start_matches n)

/-- Every relation in the literal list is stable, not just rule 120. -/
theorem literal_convergence {n : Nat} (m k : Nat) (pos : 0 < n) (late : n*(n+1)+1 ≤ k) :
    literalState n m (k+1) = literalState n m k := by
  cases k with
  | zero => omega
  | succ t =>
    have before : n*(n+1) ≤ t := by omega
    have h := literal_matches n m (t+1)
    rw [branch_convergence_next m t pos before] at h
    calc
      literalState n m (t+1+1) = round n 2 m candidate (literalState n m (t+1)) := literal_next n m (t+1)
      _ = round n 2 m candidate (literalState n m t) := round_of_matches pos h (literal_matches n m t)
      _ = literalState n m (t+1) := (literal_next n m t).symm

/-- At or after the bound, the entire literal list agrees with every later round. -/
theorem literalState_stable {n : Nat} (m : Nat) (pos : 0 < n) {k t : Nat}
    (late : n*(n+1)+1 ≤ k) (more : k ≤ t) : literalState n m t = literalState n m k := by
  induction t, more using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    rw [literal_convergence m t pos (Nat.le_trans late h), ih]

/-- Replacing the official clock by the shorter clock preserves every answer. -/
theorem answer_at_quadratic_clock {n : Nat} (m : Nat) (pos : 0 < n) :
    answer n 2 m candidate = clockAnswer n m (n*(n+1)) := by
  change clockAnswer n m (candidate.length * n^2) = _
  apply clockAnswer_stable m pos (Nat.le_refl _)
  rw [show candidate.length = 120 by rfl]
  calc
    n * (n+1) ≤ n * (2*n) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * n^2 := by rw [Nat.pow_two]; ac_rfl
    _ ≤ 120 * n^2 := Nat.mul_le_mul_right _ (by decide)

end EqualBench.VertexRound
