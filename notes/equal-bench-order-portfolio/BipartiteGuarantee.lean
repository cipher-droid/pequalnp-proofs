import FirstTrialPaint

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio

private def pending {n : Nat} (a b c : USet n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => unpainted a b c v = true)

private theorem pending_mem {n : Nat} {a b c : USet n} {v : Fin n} :
    v ∈ pending a b c ↔ unpainted a b c v = true := by simp [pending]

private theorem pending_shrinks {n : Nat} {a b c x y z : USet n}
    (keeps : ∀ v, unpainted x y z v = true → unpainted a b c v = true)
    (witness : ∃ v, unpainted a b c v = true ∧ unpainted x y z v ≠ true) :
    (pending x y z).card < (pending a b c).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v h => pending_mem.mpr (keeps v (pending_mem.mp h)), ?_⟩
  intro eq
  obtain ⟨v, old, new⟩ := witness
  have mem : v ∈ pending a b c := pending_mem.mpr old
  rw [← eq] at mem
  exact new (pending_mem.mp mem)

private theorem old_false_of_union {n : Nat} {a b : USet n} {x : Fin n} (h : either a b x = false) :
    a x = false := by
  cases e : a x
  · rfl
  · simp [either, e] at h

private def unsettled {n : Nat} (s : State n) : Nat := (pending s.first s.second s.third).card

private structure FirstInvariant {n : Nat} (m : Nat) (s : State n) : Prop where
  initial : s.triedBase = false
  firstIndependent : Independent m s.first
  restOriented : Oriented m s.first s.second s.third
  beforePaint : someVertex (available m s.first) = true → s.second = empty ∧ s.third = empty
  honest : s.accepted = properCover m s.first s.second s.third

private theorem progress {n m : Nat} {s : State n} (h : FirstInvariant m s) (notYet : s.accepted = false) :
    FirstInvariant m (branchStep m s) ∧ unsettled (branchStep m s) < unsettled s := by
  let u := unpainted s.first s.second s.third
  have openCase : someVertex u = true := by
    cases ans : someVertex u
    · have yes := h.honest.trans (cover_if_done h.firstIndependent h.restOriented ans)
      rw [notYet] at yes
      contradiction
    · rfl
  have openEval : someVertex (unpainted s.first s.second s.third) = true := openCase
  by_cases space : someVertex (available m s.first) = true
  · let a := either s.first (least (available m s.first))
    have next : branchStep m s = ⟨false, s.base, s.tried, a, empty, empty, properCover m a empty empty⟩ := by
      simp [branchStep, notYet, openEval, h.initial, space, a]
    have clear := h.beforePaint space
    rw [next]
    constructor
    · exact ⟨rfl, extend_first h.firstIndependent,
        copy_oriented h.restOriented (fun _ hv => old_false_of_union hv), fun _ => ⟨rfl,rfl⟩, rfl⟩
    · change (pending a empty empty).card < (pending s.first s.second s.third).card
      apply pending_shrinks
      · intro v hv
        exact free_yes.mpr ⟨old_false_of_union (free_yes.mp hv).1,
          by rw [clear.1]; rfl, by rw [clear.2]; rfl⟩
      · obtain ⟨v, leastSpace⟩ := least_exists space
        refine ⟨v, free_yes.mpr ⟨(no_room.mp (least_yes.mp leastSpace).1).1,
          by rw [clear.1]; rfl, by rw [clear.2]; rfl⟩, ?_⟩
        intro free
        have yes : a v = true := either_yes.mpr (Or.inr leastSpace)
        rw [(free_yes.mp free).1] at yes
        contradiction
  · let next := paintNext m u s.second s.third
    have after : branchStep m s = ⟨false, s.base, s.tried, s.first, next.1, next.2,
        properCover m s.first next.1 next.2⟩ := by
      simp [branchStep, notYet, openEval, h.initial, space, next, u]
    rw [after]
    constructor
    · exact ⟨rfl, h.firstIndependent, paint_oriented h.restOriented openCase,
        fun impossible => (space impossible).elim, rfl⟩
    · change (pending s.first next.1 next.2).card < (pending s.first s.second s.third).card
      apply pending_shrinks
      · intro v new
        obtain ⟨a, b, c⟩ := free_yes.mp new
        have oldB : s.second v = false := by
          cases hb : s.second v
          · rfl
          · rw [(paint_keeps (m := m) (u := u) (c := s.third) v).1 hb] at b
            contradiction
        have oldC : s.third v = false := by
          cases hc : s.third v
          · rfl
          · rw [(paint_keeps (m := m) (u := u) (b := s.second) v).2 hc] at c
            contradiction
        exact free_yes.mpr ⟨a, oldB, oldC⟩
      · obtain ⟨v, old, hb | hc⟩ := paint_progress (m := m) (b := s.second) (c := s.third) openCase
        · exact ⟨v, old, fun e => Bool.noConfusion ((free_yes.mp e).2.1.symm.trans hb)⟩
        · exact ⟨v, old, fun e => Bool.noConfusion ((free_yes.mp e).2.2.symm.trans hc)⟩

private theorem no_pending {n : Nat} {a b c : USet n} (h : (pending a b c).card = 0) :
    someVertex (unpainted a b c) = false := by
  have gone : pending a b c = ∅ := Finset.card_eq_zero.mp h
  cases yes : someVertex (unpainted a b c)
  · rfl
  · obtain ⟨v, hv⟩ := someVertex_true.mp yes
    have hm := pending_mem.mpr hv
    rw [gone] at hm
    exact (Finset.notMem_empty v hm).elim

private theorem absorbing {n m : Nat} {s : State n} (k : Nat) (h : FirstInvariant m s) (yes : s.accepted = true) :
    branchSteps m k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [branchSteps, accepted_stays yes h.honest.symm, ih]

private theorem finish {n m : Nat} (k : Nat) {s : State n} (h : FirstInvariant m s) (bound : unsettled s ≤ k) :
    (branchSteps m k s).accepted = true := by
  induction k generalizing s with
  | zero =>
    have cnt : unsettled s = 0 := Nat.eq_zero_of_le_zero bound
    exact h.honest.trans (cover_if_done h.firstIndependent h.restOriented (no_pending cnt))
  | succ k ih =>
    cases status : s.accepted
    · obtain ⟨next, smaller⟩ := progress h status
      exact ih next (by omega)
    · rw [absorbing (k+1) h status]
      exact status

-- Any proper two-coloring is an invariant witness, not input to the machine.
theorem bipartite_after {n : Nat} (m clock : Nat) (positive : 0 < n) (enough : n ≤ clock) (f : USet n)
    (good : ∀ u v : Fin n, adj m u.val v.val = true → f u ≠ f v) :
    (branchSteps m clock (start n)).accepted = true := by
  have hfree : someVertex (unpainted (empty (n := n)) empty empty) = true :=
    someVertex_true.mpr ⟨⟨0, positive⟩, rfl⟩
  have hstart : FirstInvariant m (start n) :=
    ⟨rfl, fun _ _ falseIn _ => Bool.noConfusion falseIn,
      oriented_empty (f := f) (fun u v _ _ => good u v), fun _ => ⟨rfl,rfl⟩,
      by simp [start, properCover, hfree]⟩
  have count : (pending (empty (n := n)) empty empty).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  exact finish clock hstart ((by simpa [unsettled, start] using count : unsettled (start n) ≤ n).trans enough)

theorem clockAnswer_bipartite {n : Nat} (m clock : Nat) (positive : 0 < n) (enough : n ≤ clock)
    (f : USet n) (good : ∀ u v : Fin n, adj m u.val v.val = true → f u ≠ f v) :
    clockAnswer n m clock = true := by
  rw [clockAnswer_eq_branch m clock positive]
  exact bipartite_after m clock positive enough f good

theorem answer_of_bipartite {n : Nat} (m : Nat) (positive : 0 < n) (f : USet n)
    (good : ∀ u v : Fin n, adj m u.val v.val = true → f u ≠ f v) : answer n 2 m candidate = true := by
  have len : candidate.length = 120 := rfl
  have clock : n ≤ candidate.length * n ^ 2 := by
    rw [Nat.pow_two, len]
    calc
      n = 1 * n := (Nat.one_mul _).symm
      _ ≤ (120 * n) * n := Nat.mul_le_mul_right _ (by omega)
      _ = 120 * (n * n) := Nat.mul_assoc ..
  exact clockAnswer_bipartite m _ positive clock f good

end EqualBench.VertexRound
