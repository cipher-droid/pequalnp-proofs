import PendantFirstReset

namespace EqualBench.VertexRound.PendantRetry

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio

/-- All seeds with a smaller label than the next seed `k`. -/
def triedPrefix (n k : Nat) : USet n := fun v => decide (v.val < k)

/-- The maximal first class for a retry whose selected clique vertex is `r`. -/
def wing (n r : Nat) : USet n := fun v => decide (v.val = r ∨ 4 ≤ v.val)

/-- A retry retains the saved hub and the set of retired seeds. -/
def retryState (n k : Nat) (a b c : USet n) : State n :=
  ⟨true, hub n, triedPrefix n k, a, b, c, false⟩

/-- The boundary between two trials, before the next seed is loaded. -/
def resetState (n k : Nat) : State n := retryState n k empty empty empty

@[local simp] private theorem empty_union {n : Nat} (a : USet n) : either empty a = a := rfl

@[local simp] private theorem union_empty {n : Nat} (a : USet n) : either a empty = a := by
  funext v
  simp [either, empty]

theorem least_untried {n k : Nat} (hk : k < n) : least (without (triedPrefix n k)) = ident k := by
  apply least_at (without (triedPrefix n k)) hk
  · simp [without, triedPrefix]
  · intro v smaller
    simp [without, triedPrefix, smaller]

theorem prefix_add {n k : Nat} : either (triedPrefix n k) (ident k) = triedPrefix n (k+1) := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [either_yes, triedPrefix, ident, decide_eq_true_eq]
  omega

private theorem hub_free {n : Nat} (hn : 4 ≤ n) (a : USet n)
    (out : a ⟨0, by omega⟩ = false) : someVertex (unpainted a empty empty) = true :=
  someVertex_true.mpr ⟨⟨0, by omega⟩, free_yes.mpr ⟨out, rfl, rfl⟩⟩

private theorem load_seed {n k : Nat} (hn : 4 ≤ n) (pos : 0 < k) (hk : k < n) :
    branchStep (pendantMask n) (resetState n k) = retryState n k (ident k) empty empty := by
  have hasSeed : someVertex (least (without (triedPrefix n k))) = true := by
    rw [least_untried hk]
    exact someVertex_true.mpr ⟨⟨k,hk⟩, by simp [ident]⟩
  have outside : ∀ v : Fin n, without (triedPrefix n k) v = true → v.val ≠ 0 := by
    intro v hv
    simp [without, triedPrefix] at hv
    omega
  have reset := hub_repair_least hn (hub n) (without (triedPrefix n k)) hub_yes outside hasSeed
  have full : someVertex (unpainted (empty : USet n) empty empty) = true := has_full (by omega)
  have reject : properCover (pendantMask n) (ident k : USet n) empty empty = false :=
    open_cover (hub_free hn _ (by simp [ident, Nat.ne_of_lt pos]))
  rw [least_untried hk] at hasSeed reset
  simp [branchStep, resetState, retryState, full, empty_none, hasSeed, reset, least_untried hk, reject]

private theorem greedy_step {n k : Nat} (hn : 4 ≤ n) {a : USet n}
    (present : someVertex a = true) (room : someVertex (available (pendantMask n) a) = true)
    (notHub : (either a (least (available (pendantMask n) a))) ⟨0, by omega⟩ = false) :
    branchStep (pendantMask n) (retryState n k a empty empty) =
      retryState n k (either a (least (available (pendantMask n) a))) empty empty := by
  have out : a ⟨0, by omega⟩ = false := old_of_union_false notHub
  have reject : properCover (pendantMask n) (either a (least (available (pendantMask n) a))) empty empty = false :=
    open_cover (hub_free hn _ notHub)
  simp [branchStep, retryState, present, room, hub_free hn a out, reject]

private theorem wing_independent {n r : Nat} (pos : 0 < r) (small : r < 4) :
    Independent (pendantMask n) (wing n r) := by
  intro v w hv hw
  apply false_of_no
  intro edge
  have rule := (pendant_adj v.isLt w.isLt).mp edge
  simp only [wing, decide_eq_true_eq] at hv hw
  omega

theorem wing_room {n r : Nat} (hn : 4 ≤ n) (pos : 0 < r) (small : r < 4) (a : USet n)
    (core : a ⟨r, by omega⟩ = true) (subset : ∀ v, a v = true → wing n r v = true) :
    available (pendantMask n) a = both (wing n r) (without a) := by
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [no_room, both_yes]
  constructor
  · rintro ⟨out, noEdges⟩
    have near := noEdges ⟨r, by omega⟩ core
    have member : wing n r v = true := by
      by_contra outside
      have missing : ¬(v.val = r ∨ 4 ≤ v.val) := by simpa [wing] using outside
      have hit : adj (pendantMask n) v.val r = true :=
        (pendant_adj v.isLt (show r < n by omega)).mpr ⟨by omega, Or.inl ⟨by omega, small⟩⟩
      rw [hit] at near
      contradiction
    exact ⟨member, by simp [without, out]⟩
  · rintro ⟨member,out⟩
    exact ⟨by simpa [without] using out, fun w hw => wing_independent pos small v w member (subset w hw)⟩

private theorem leaf_room {n k : Nat} (hk : k < n) (leaf : 4 ≤ k) (v : Fin n) :
    available (pendantMask n) (ident k) v = true ↔ v.val ≠ k ∧ v.val ≠ 0 := by
  rw [no_room]
  simp only [ident, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨different, noEdges⟩
    refine ⟨different, ?_⟩
    intro zero
    have edge : adj (pendantMask n) v.val k = true := by
      rw [adj_comm]
      exact (pendant_leaf hk leaf v.val v.isLt).mpr zero
    have bad := noEdges (⟨k,hk⟩ : Fin n) rfl
    change adj (pendantMask n) v.val k = false at bad
    rw [edge] at bad
    contradiction
  · rintro ⟨different, notHub⟩
    refine ⟨different, fun w eq => ?_⟩
    apply false_of_no
    intro edge
    rw [adj_comm, eq] at edge
    exact notHub ((pendant_leaf hk leaf v.val v.isLt).mp edge)

private def scanSet (n r k t : Nat) : USet n :=
  fun v => decide (v.val = r ∨ v.val = k ∨ (4 ≤ v.val ∧ v.val < t))

private def scanClock (k t : Nat) : Nat := t - 4 - if 4 ≤ k ∧ k < t then 1 else 0

private theorem scan_init {n k : Nat} : scanSet n k k 4 = ident k := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [scanSet, ident, decide_eq_true_eq]
  omega

private theorem scan_full {n r k : Nat} (seed : k = r ∨ 4 ≤ k) : scanSet n r k n = wing n r := by
  funext v
  apply Bool.eq_iff_iff.mpr
  have := v.isLt
  simp only [scanSet, wing, decide_eq_true_eq]
  omega

private theorem scan_grow {n r k t : Nat} (ht : 4 ≤ t) :
    either (scanSet n r k t) (ident t) = scanSet n r k (t+1) := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [either_yes, scanSet, ident, decide_eq_true_eq]
  omega

private theorem scan_skip {n r k : Nat} (leaf : 4 ≤ k) : scanSet n r k (k+1) = scanSet n r k k := by
  rw [← scan_grow leaf]
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [either_yes, scanSet, ident, decide_eq_true_eq]
  tauto

private theorem scan_room {n r k t : Nat} (hn : 4 ≤ n) (pos : 0 < r) (small : r < 4)
    (seed : k = r ∨ 4 ≤ k) (ht : 4 ≤ t) (v : Fin n) :
    available (pendantMask n) (scanSet n r k t) v = true ↔ t ≤ v.val ∧ v.val ≠ k := by
  rw [wing_room hn pos small _ (by simp [scanSet])]
  · simp [both, wing, without, scanSet]
    omega
  · intro w hw
    simp only [scanSet, wing, decide_eq_true_eq] at hw ⊢
    omega

private theorem leaf_add_core {n k : Nat} (hn : 4 ≤ n) (hk : k < n) (leaf : 4 ≤ k) :
    branchStep (pendantMask n) (retryState n k (ident k) empty empty) =
      retryState n k (scanSet n 1 k 4) empty empty := by
  let a : USet n := ident k
  let m := pendantMask n
  have oneRoom : available m a ⟨1, by omega⟩ = true := (leaf_room hk leaf _).mpr (by simp; omega)
  have room : someVertex (available m a) = true := someVertex_true.mpr ⟨⟨1, by omega⟩, oneRoom⟩
  have leastOne : least (available m a) = ident 1 := by
    apply least_at _ (show 1 < n by omega) oneRoom
    intro v before
    exact false_of_no fun yes => (leaf_room hk leaf v).mp yes |>.2 (by omega)
  have grow : either a (ident 1) = scanSet n 1 k 4 := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [a, either_yes, ident, scanSet, decide_eq_true_eq]
    omega
  have present : someVertex a = true := someVertex_true.mpr ⟨⟨k,hk⟩, by simp [a,ident]⟩
  have step := greedy_step (k := k) hn present room (by rw [leastOne, grow]; simp [scanSet]; omega)
  rwa [leastOne, grow] at step

private theorem scan_step {n r k t : Nat} (hn : 4 ≤ n) (pos : 0 < r) (small : r < 4)
    (seed : k = r ∨ 4 ≤ k) (ht : 4 ≤ t) (more : t < n) (different : t ≠ k) :
    branchStep (pendantMask n) (retryState n k (scanSet n r k t) empty empty) =
      retryState n k (scanSet n r k (t+1)) empty empty := by
  let a := scanSet n r k t
  let m := pendantMask n
  have atT : available m a ⟨t,more⟩ = true := (scan_room hn pos small seed ht _).mpr ⟨le_rfl,different⟩
  have room : someVertex (available m a) = true := someVertex_true.mpr ⟨⟨t,more⟩, atT⟩
  have next : least (available m a) = ident t := by
    apply least_at _ more atT
    intro v before
    exact false_of_no fun h => Nat.not_le_of_lt before ((scan_room hn pos small seed ht v).mp h).1
  have present : someVertex a = true := someVertex_true.mpr ⟨⟨r,by omega⟩, by simp [a,scanSet]⟩
  have step := greedy_step (k := k) hn present room (by
    rw [next, scan_grow ht]; simp [scanSet, Nat.ne_of_lt pos]; omega)
  rwa [next, scan_grow ht] at step

private theorem scan_steps {n r k : Nat} (hn : 4 ≤ n) (pos : 0 < r) (small : r < 4)
    (seed : k = r ∨ 4 ≤ k) (t : Nat) (ht : 4 ≤ t) (bound : t ≤ n) :
    branchSteps (pendantMask n) (scanClock k t) (retryState n k (scanSet n r k 4) empty empty) =
      retryState n k (scanSet n r k t) empty empty := by
  induction t, ht using Nat.le_induction with
  | base => simp [scanClock, branchSteps]
  | succ t hprev ih =>
    by_cases same : t = k
    · subst t
      have noTick : scanClock k (k+1) = scanClock k k := by
        simp [scanClock, hprev]; omega
      rw [noTick, ih (by omega), scan_skip hprev]
    · have test : (4 ≤ k ∧ k < t+1) ↔ (4 ≤ k ∧ k < t) := by omega
      have tick : scanClock k (t+1) = scanClock k t + 1 := by
        unfold scanClock
        rw [if_congr test rfl rfl]
        split <;> omega
      rw [tick, branchSteps_add, ih (by omega)]
      exact scan_step hn pos small seed hprev (by omega) same

/-- A retry has completed its independent first class at local time `n-3`. -/
theorem retry_grown {n k : Nat} (hn : 4 ≤ n) (pos : 0 < k) (hk : k < n) :
    ∃ r, 0 < r ∧ r < 4 ∧ branchSteps (pendantMask n) (n-3) (resetState n k) =
      retryState n k (wing n r) empty empty := by
  by_cases small : k < 4
  · refine ⟨k,pos,small,?_⟩
    have clock : scanClock k n = n-4 := by
      simp [scanClock, show ¬ 4 ≤ k by omega]
    have trace := scan_steps (r := k) (k := k) hn pos small (Or.inl rfl) n hn (le_refl n)
    rw [clock, scan_init, scan_full (Or.inl rfl)] at trace
    rw [show n-3 = 1+(n-4) by omega, branchSteps_add]
    change branchSteps (pendantMask n) (n-4) (branchStep (pendantMask n) (resetState n k)) = _
    rwa [load_seed hn pos hk]
  · have leaf : 4 ≤ k := by omega
    refine ⟨1,by decide,by decide,?_⟩
    have clock : scanClock k n = n-5 := by
      simp [scanClock, leaf, hk]; omega
    have trace := scan_steps (r := 1) (k := k) hn (by decide) (by decide) (Or.inr leaf) n hn (le_refl n)
    rw [clock, scan_full (Or.inr leaf)] at trace
    rw [show n-3 = 2+(n-5) by omega, branchSteps_add]
    change branchSteps (pendantMask n) (n-5)
      (branchStep (pendantMask n) (branchStep (pendantMask n) (resetState n k))) = _
    rwa [load_seed hn pos hk, leaf_add_core hn hk leaf]

end EqualBench.VertexRound.PendantRetry
