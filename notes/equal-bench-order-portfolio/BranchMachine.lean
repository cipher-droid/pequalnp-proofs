import VertexEquivalence

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio

@[local simp] private theorem no_gate {n : Nat} (a : USet n) : gate false a = empty := rfl

@[local simp] private theorem yes_gate {n : Nat} (a : USet n) : gate true a = a := rfl

@[local simp] private theorem empty_left {n : Nat} (a : USet n) : either empty a = a := rfl

@[local simp] private theorem empty_right {n : Nat} (a : USet n) : either a empty = a := by
  funext x
  simp [either, empty]

def repairStart {n : Nat} (m : Nat) (base seed : USet n) : USet n :=
  either (both base (without (neighbors m seed))) seed

def paintNext {n : Nat} (m : Nat) (u b c : USet n) : USet n × USet n :=
  let toC := both u (neighbors m b)
  let toB := both u (neighbors m c)
  let fresh := if someVertex (either toC toB) then empty else least u
  (either b (either toB fresh), either c toC)

-- An alternative form using mutually exclusive control-flow branches.
def branchStep {n : Nat} (m : Nat) (s : State n) : State n :=
  let a := s.first
  let b := s.second
  let c := s.third
  let u := unpainted a b c
  let space := available m a
  let seed := least (without s.tried)
  let failed := !s.accepted && !someVertex u
  let sets : USet n × USet n × USet n :=
    if s.accepted then (a,b,c)
    else if someVertex u then
      if !s.triedBase || someVertex a then
        if someVertex space then (either a (least space), empty, empty)
        else (a, paintNext m u b c)
      else if someVertex seed then (repairStart m s.base seed, empty, empty)
      else (empty,empty,empty)
    else (empty,empty,empty)
  let base := if failed && !s.triedBase then either s.base a else s.base
  let tried := if failed then if s.triedBase then either s.tried seed else either s.tried a else s.tried
  ⟨s.triedBase || failed, base, tried, sets.1, sets.2.1, sets.2.2,
    properCover m sets.1 sets.2.1 sets.2.2⟩

-- The fields below are only used to select branches, so Boolean case analysis is finite.
set_option maxHeartbeats 950000 in
theorem step_eq_branch {n : Nat} (m : Nat) (s : State n) : step m s = branchStep m s := by
  have fresh (b : Bool) (p : USet n) : gate (!b) p = (if b then empty else p) := by
    cases b <;> simp
  unfold step branchStep
  dsimp only
  rw [fresh]
  cases s.accepted
  · cases someVertex (unpainted s.first s.second s.third)
    · cases s.triedBase <;> simp
    · cases s.triedBase
      · cases someVertex (available m s.first) <;> simp [paintNext]
      · cases someVertex s.first
        · cases someVertex (least (without s.tried)) <;> simp [repairStart]
        · cases someVertex (available m s.first) <;> simp [paintNext]
  · simp

def branchSteps {n : Nat} (m : Nat) : Nat → State n → State n
  | 0, s => s
  | k + 1, s => branchSteps m k (branchStep m s)

theorem steps_eq_branch {n : Nat} (m k : Nat) (s : State n) : steps m k s = branchSteps m k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [steps, branchSteps, step_eq_branch, ih]

theorem clockAnswer_eq_branch {n : Nat} (m clock : Nat) (nonempty : 0 < n) :
    clockAnswer n m clock = (branchSteps m clock (start n)).accepted := by
  rw [clockAnswer_eq_vertex m clock nonempty, steps_eq_branch]

theorem answer_eq_branch {n : Nat} (m : Nat) (nonempty : 0 < n) :
    answer n 2 m candidate = (branchSteps m (candidate.length * n ^ 2) (start n)).accepted := by
  rw [answer_eq_vertex m nonempty, steps_eq_branch]

theorem flag_consistent {n : Nat} (m : Nat) (s : State n) :
    (branchStep m s).accepted = properCover m (branchStep m s).first (branchStep m s).second
      (branchStep m s).third := rfl

theorem accepted_stays {n : Nat} {m : Nat} {s : State n} (ok : s.accepted = true)
    (consistent : properCover m s.first s.second s.third = s.accepted) : branchStep m s = s := by
  cases s with
  | mk triedBase base tried a b c accepted =>
    change accepted = true at ok
    change properCover m a b c = accepted at consistent
    simp [branchStep, ok, consistent]

theorem branchSteps_add {n : Nat} (m a b : Nat) (s : State n) :
    branchSteps m (a+b) s = branchSteps m b (branchSteps m a s) := by
  induction a generalizing s with
  | zero => simp [branchSteps]
  | succ a ih =>
    rw [Nat.succ_add, branchSteps, branchSteps, ih]

end EqualBench.VertexRound
