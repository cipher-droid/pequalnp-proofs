import ClashBudget

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio

private structure Reachable {n : Nat} (m : Nat) (s : State n) : Prop where
  honest : properCover m s.first s.second s.third = s.accepted
  beforePaint : someVertex (available m s.first) = true → s.second = empty ∧ s.third = empty
  beforeSeeds : s.triedBase = false → s.tried = empty
  activeSeed : s.triedBase = true → someVertex s.first = true → someVertex (without s.tried) = true
  firstGood : Independent m s.first
  baseGood : Independent m s.base
  baseEmpty : s.triedBase = false → s.base = empty
  singleFront : SingleFront m s.first s.second s.third

private theorem start_ok {n m : Nat} (pos : 0 < n) : Reachable m (start n) := by
  exact ⟨proper_empty m pos, fun _ => ⟨rfl,rfl⟩, fun _ => rfl,
    fun impossible _ => Bool.noConfusion impossible, independent_empty m, independent_empty m,
    fun _ => rfl, singleFront_empty m _⟩

private def pending {n : Nat} (s : State n) : Nat := countVertices (unpainted s.first s.second s.third)

private def seedsLeft {n : Nat} (s : State n) : Nat := countVertices (without s.tried)

private def conflictCost {n : Nat} (m : Nat) (s : State n) : Nat := (clashes m s.first s.second s.third).toNat

private def rawRank {n : Nat} (m : Nat) (s : State n) : Nat := n * seedsLeft s + (pending s + conflictCost m s)

private def rank {n : Nat} (m : Nat) (s : State n) : Nat := rawRank m s - n

private theorem empty_classes {n m : Nat} {s : State n} (pos : 0 < n) (good : Reachable m s)
    (first : s.first = empty) : s.second = empty ∧ s.third = empty := by
  apply good.beforePaint
  rw [first, available_empty]
  exact has_full pos

private theorem covered_has_first {n m : Nat} {s : State n} (pos : 0 < n) (h : Reachable m s)
    (covered : someVertex (unpainted s.first s.second s.third) = false) : someVertex s.first = true := by
  apply true_of_not_false
  intro noFirst
  have a := empty_of_none noFirst
  obtain ⟨b,c⟩ := empty_classes pos h a
  rw [a,b,c] at covered
  exact Bool.noConfusion ((has_full pos).symm.trans covered)

private theorem floor {n m : Nat} {s : State n} (pos : 0 < n) (h : Reachable m s) : n ≤ rawRank m s := by
  by_cases has : someVertex (without s.tried) = true
  · have hi : n ≤ n * seedsLeft s := by
      simpa [seedsLeft] using Nat.mul_le_mul_left n (count_pos has)
    unfold rawRank
    omega
  · have g : s.triedBase = true := by
      apply true_of_not_false
      intro no
      apply has
      rw [h.beforeSeeds no]
      exact has_full pos
    have a := empty_of_none (false_of_no (fun yes => has (h.activeSeed g yes)))
    obtain ⟨b,c⟩ := empty_classes pos h a
    unfold rawRank pending
    rw [a,b,c, show unpainted (empty (n := n)) empty empty = (fun _ => true) from rfl, count_full]
    omega

private theorem rank_from_raw {n m : Nat} {s v : State n} (pos : 0 < n) (inv : Reachable m v)
    (down : rawRank m v < rawRank m s) : rank m v < rank m s := by
  have room := floor pos inv
  unfold rank
  omega

private theorem rank_reset {n m : Nat} {s v : State n} (paid : seedsLeft v < seedsLeft s)
    (was : conflictCost m s = 1) (clear : conflictCost m v = 0) : rawRank m v < rawRank m s := by
  have charge := Nat.mul_le_mul_left n (Nat.succ_le_of_lt paid)
  rw [Nat.mul_succ] at charge
  have cap : pending v ≤ n := count_le _
  unfold rawRank
  omega

private theorem rank_work {n m : Nat} {s v : State n} (same : seedsLeft v = seedsLeft s)
    (mark : pending v + conflictCost m v < pending s + conflictCost m s) : rawRank m v < rawRank m s := by
  unfold rawRank
  rw [same]
  exact Nat.add_lt_add_left mark _

private theorem rank_clean_work {n m : Nat} {s v : State n} (same : seedsLeft v = seedsLeft s)
    (clean : conflictCost m v = 0) (mark : pending v < pending s) : rawRank m v < rawRank m s := by
  apply rank_work same
  omega

private def failedSeeds {n : Nat} (s : State n) : USet n :=
  either s.tried (if s.triedBase then least (without s.tried) else s.first)

private def cleared {n : Nat} (s : State n) : State n :=
  ⟨true, if s.triedBase then s.base else either s.base s.first, failedSeeds s, empty,empty,empty,false⟩

private theorem clear_step {n m : Nat} {s : State n} (pos : 0 < n) (nok : s.accepted = false)
    (covered : someVertex (unpainted s.first s.second s.third) = false) :
    branchStep m s = cleared s := by
  cases hg : s.triedBase <;> simp [branchStep, cleared, failedSeeds, nok, covered, hg, proper_empty m pos]

private theorem clear_ok {n m : Nat} {s : State n} (pos : 0 < n) (h : Reachable m s) : Reachable m (cleared s) := by
  have baseGood : Independent m (cleared s).base := by
    change Independent m (if s.triedBase then s.base else either s.base s.first)
    cases t : s.triedBase with
    | false =>
      simp only [Bool.false_eq_true, ite_false, h.baseEmpty t]
      exact h.firstGood
    | true => simpa [t] using h.baseGood
  exact ⟨proper_empty m pos, fun _ => ⟨rfl,rfl⟩, fun bad => Bool.noConfusion bad,
    fun _ bad => Bool.noConfusion ((empty_none n).symm.trans bad), independent_empty m, baseGood,
    fun bad => Bool.noConfusion bad, singleFront_empty m _⟩

private theorem clear_pays {n m : Nat} {s : State n} (inv : Reachable m s)
    (hasFirst : someVertex s.first = true) : seedsLeft (cleared s) < seedsLeft s := by
  change countVertices (without (failedSeeds s)) < countVertices (without s.tried)
  by_cases h : s.triedBase = true
  · simpa only [failedSeeds, ite_eq_left h] using fewer_untried_seed (inv.activeSeed h hasFirst)
  · have hh := false_of_no h
    obtain ⟨v, hv⟩ := someVertex_true.mp hasFirst
    have clean : s.tried v = false := by rw [inv.beforeSeeds hh]; rfl
    simpa only [failedSeeds, ite_eq_right h] using fewer_untried ⟨v, clean, hv⟩

private def shape {n : Nat} (m : Nat) (old : State n) (a b c : USet n) : State n :=
  ⟨old.triedBase, old.base, old.tried, a,b,c,properCover m a b c⟩

private theorem phase_seed {n m : Nat} {s : State n} (h : Reachable m s)
    (running : (!s.triedBase || someVertex s.first) = true) (on : s.triedBase = true) :
    someVertex (without s.tried) = true :=
  h.activeSeed on (by simpa [on] using running)

private theorem rank_grow {n m : Nat} {s : State n} (inv : Reachable m s)
    (canGrow : someVertex (available m s.first) = true) :
    rawRank m (shape m s (either s.first (least (available m s.first))) empty empty) < rawRank m s := by
  let next := shape m s (either s.first (least (available m s.first))) empty empty
  have cost : conflictCost m next = 0 := by
    change (clashes m (either s.first (least (available m s.first))) empty empty).toNat = 0
    rw [no_clash_first (extend_first inv.firstGood)]
    rfl
  apply rank_clean_work (s := s) (v := next) rfl cost
  obtain ⟨b,c⟩ := inv.beforePaint canGrow
  unfold pending
  rw [b,c]
  exact grew_union canGrow

private theorem open_phase {n m : Nat} {s : State n} (pos : 0 < n) (h : Reachable m s)
    (nok : s.accepted = false) (uncovered : someVertex (unpainted s.first s.second s.third) = true) :
    Reachable m (branchStep m s) ∧ (branchStep m s = s ∨ rank m (branchStep m s) < rank m s) := by
  by_cases running : (!s.triedBase || someVertex s.first) = true
  · by_cases canGrow : someVertex (available m s.first) = true
    · let updated := shape m s (either s.first (least (available m s.first))) empty empty
      have e : branchStep m s = updated := by
        simp [branchStep, updated, shape, nok, uncovered, running, canGrow]
      have inv : Reachable m updated :=
        ⟨rfl, fun _ => ⟨rfl,rfl⟩, h.beforeSeeds, fun on _ => phase_seed (s := s) h running on,
          extend_first h.firstGood, h.baseGood, h.baseEmpty, singleFront_empty m _⟩
      rw [e]
      exact ⟨inv, Or.inr (rank_from_raw pos inv (rank_grow h canGrow))⟩
    · let pair := paintNext m (unpainted s.first s.second s.third) s.second s.third
      let updated := shape m s s.first pair.1 pair.2
      have e : branchStep m s = updated := by
        simp [branchStep, updated, shape, pair, nok, uncovered, running, canGrow]
      have inv : Reachable m updated := ⟨rfl, fun impossible => (canGrow impossible).elim,
        h.beforeSeeds, fun on _ => phase_seed (s := s) h running on,
        h.firstGood, h.baseGood, h.baseEmpty, paint_singleFront h.singleFront⟩
      rw [e]
      have less : rawRank m updated < rawRank m s := rank_work rfl (paint_budget h.singleFront uncovered)
      exact ⟨inv, Or.inr (rank_from_raw pos inv less)⟩
  · have halt := false_of_no running
    have on : s.triedBase = true := by
      apply true_of_not_false
      intro hoff
      simp [hoff] at halt
    have a : s.first = empty := empty_of_none (by simpa [on] using halt)
    obtain ⟨b,c⟩ := empty_classes pos h a
    by_cases seed : someVertex (least (without s.tried)) = true
    · let updated := shape m s (repairStart m s.base (least (without s.tried))) empty empty
      have eq : branchStep m s = updated := by
        simp [branchStep, updated, shape, nok, uncovered, running, seed]
      have nonempty : someVertex (without s.tried) = true := by
        obtain ⟨v, hv⟩ := someVertex_true.mp seed
        exact someVertex_true.mpr ⟨v, (least_yes.mp hv).1⟩
      have good := repaired_independent (p := without s.tried) h.baseGood
      have inv : Reachable m updated := ⟨rfl, fun _ => ⟨rfl,rfl⟩, h.beforeSeeds, fun _ _ => nonempty,
        good, h.baseGood, h.baseEmpty, singleFront_empty m _⟩
      have less : pending updated < pending s := by
        unfold pending
        change countVertices (unpainted (repairStart m s.base (least (without s.tried))) empty empty) < _
        rw [a,b,c]
        exact seeded_shrinks seed
      rw [eq]
      have cost : conflictCost m updated = 0 := by
        change (clashes m (repairStart m s.base (least (without s.tried))) empty empty).toNat = 0
        rw [no_clash_first good]
        rfl
      exact ⟨inv, Or.inr (rank_from_raw pos inv (rank_clean_work rfl cost less))⟩
    · have fixed : branchStep m s = s := by
        calc
          _ = ⟨s.triedBase, s.base, s.tried, empty,empty,empty,false⟩ := by
            simp [branchStep, nok, uncovered, running, seed, proper_empty m pos]
          _ = ⟨s.triedBase, s.base, s.tried, s.first,s.second,s.third,s.accepted⟩ := by rw [a,b,c,nok]
          _ = s := by cases s; rfl
      rw [fixed]
      exact ⟨h, Or.inl rfl⟩

private theorem progress_or_fixed {n m : Nat} {s : State n} (pos : 0 < n) (inv : Reachable m s) :
    Reachable m (branchStep m s) ∧ (branchStep m s = s ∨ rank m (branchStep m s) < rank m s) := by
  cases now : s.accepted with
  | true =>
    have fixed := accepted_stays now inv.honest
    rw [fixed]
    exact ⟨inv, Or.inl rfl⟩
  | false =>
    cases covered : someVertex (unpainted s.first s.second s.third) with
    | true => exact open_phase pos inv now covered
    | false =>
      rw [clear_step pos now covered]
      have next : Reachable m (cleared s) := clear_ok pos inv
      have was : conflictCost m s = 1 := by
        unfold conflictCost
        rw [failed_clashes covered (inv.honest.trans now)]
        rfl
      have clearedCost : conflictCost m (cleared s) = 0 := by
        change (clashes m (empty (n := n)) empty empty).toNat = 0
        rw [no_clash_first (independent_empty m)]
        rfl
      exact ⟨next, Or.inr (rank_from_raw pos next
        (rank_reset (clear_pays inv (covered_has_first pos inv covered)) was clearedCost))⟩

private theorem holds_after {n m : Nat} {s : State n} (fixed : branchStep m s = s) (r : Nat) :
    branchSteps m r s = s := by
  induction r with
  | zero => rfl
  | succ r ih => rw [branchSteps, fixed, ih]

private theorem fixed_in {n m : Nat} (pos : 0 < n) (k : Nat) {s : State n} (inv : Reachable m s)
    (bound : rank m s ≤ k) : branchStep m (branchSteps m k s) = branchSteps m k s := by
  induction k generalizing s with
  | zero =>
    change branchStep m s = s
    rcases (progress_or_fixed pos inv).2 with fixed | down
    · exact fixed
    · omega
  | succ k ih =>
    rcases progress_or_fixed pos inv with ⟨next, fixed | down⟩
    · rw [holds_after fixed (k+1)]
      exact fixed
    · exact ih next (by omega)

-- All seven live fields reach a fixed point for every graph, including rejected ones.
theorem branch_convergence {n : Nat} (m k : Nat) (pos : 0 < n) (late : n^2 ≤ k) :
    branchStep m (branchSteps m k (start n)) = branchSteps m k (start n) := by
  apply fixed_in pos k (start_ok pos)
  have r : rank m (start n) = n^2 := by
    change n * countVertices (fun _ : Fin n => true) +
      (countVertices (fun _ : Fin n => true) + (clashes m empty empty (empty (n := n))).toNat) - n = _
    rw [count_full, no_clash_first (independent_empty m)]
    simp [Bool.toNat, Nat.pow_two]
  exact r ▸ late

theorem branch_convergence_next {n : Nat} (m k : Nat) (pos : 0 < n) (late : n^2 ≤ k) :
    branchSteps m (k+1) (start n) = branchSteps m k (start n) := by
  rw [branchSteps_add]
  exact branch_convergence m k pos late

theorem clockAnswer_stable {n : Nat} (m : Nat) (pos : 0 < n) {k t : Nat}
    (late : n^2 ≤ k) (more : k ≤ t) : clockAnswer n m t = clockAnswer n m k := by
  rw [clockAnswer_eq_branch m t pos, clockAnswer_eq_branch m k pos]
  rw [show t = k + (t-k) by omega, branchSteps_add, holds_after (branch_convergence m k pos late)]

end EqualBench.VertexRound
