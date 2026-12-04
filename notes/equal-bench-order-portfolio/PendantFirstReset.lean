import PendantTrial
import ClashBudget

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio

def ident {n : Nat} (k : Nat) : USet n := fun v => decide (v.val = k)

private def otherTwo (n : Nat) : USet n := fun v => decide (v.val = 2 ∨ v.val = 3)

private def filled (n t : Nat) : USet n := fun v => decide (v.val = 1 ∨ (4 ≤ v.val ∧ v.val < t))

private def trial {n : Nat} (a b c : USet n) : State n := ⟨false, empty, empty, a, b, c, false⟩

private def late (n t : Nat) : State n := trial (hub n) (filled n t) (otherTwo n)

@[local simp] private theorem empty_union {n : Nat} (a : USet n) : either empty a = a := rfl

@[local simp] private theorem union_empty {n : Nat} (a : USet n) : either a empty = a := by
  funext v
  simp [either, empty]

private theorem empty_neighbors {n : Nat} (m : Nat) : neighbors m (empty : USet n) = empty := by
  funext v
  apply noVertex.mpr
  intro w
  simp [empty]

private theorem no_front_right {n : Nat} (u : USet n) : both u empty = empty := by
  funext v
  simp [both, empty]

theorem least_at {n k : Nat} (a : USet n) (hk : k < n)
    (here : a ⟨k,hk⟩ = true) (before : ∀ (v : Fin n), v.val < k → a v = false) : least a = ident k := by
  have found : least a ⟨k,hk⟩ = true := least_yes.mpr ⟨here, before⟩
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [ident, decide_eq_true_eq]
  exact ⟨fun h => congrArg Fin.val (least_unique h found), fun h => (Fin.ext h : v = ⟨k,hk⟩) ▸ found⟩

theorem open_cover {n m : Nat} {a b c : USet n}
    (h : someVertex (unpainted a b c) = true) : properCover m a b c = false := by
  simp [properCover, h]

private theorem triangle_clash {n : Nat} (hn : 4 ≤ n) (a b : USet n) :
    properCover (pendantMask n) a b (otherTwo n) = false := by
  let p : Fin n := ⟨2, by omega⟩
  let q : Fin n := ⟨3, by omega⟩
  have edge : adj (pendantMask n) p.val q.val = true :=
    (pendant_adj p.isLt q.isLt).mpr (by
      change (2 : Nat) ≠ 3 ∧ (2 < 4 ∧ 3 < 4 ∨ 2 = 0 ∧ 4 ≤ 3 ∨ 3 = 0 ∧ 4 ≤ 2)
      decide)
  have bad : clashes (pendantMask n) a b (otherTwo n) = true := by
    apply true_of_not_false
    intro h
    have no := (clashes_false.mp h).2.2 p q (by simp [otherTwo,p]) (by simp [otherTwo,q])
    exact Bool.noConfusion (edge.symm.trans no)
  change ((!someVertex (unpainted a b (otherTwo n))) && !clashes (pendantMask n) a b (otherTwo n)) = false
  simp [bad]

theorem paint_begin {n : Nat} (m : Nat) (u : USet n) :
    paintNext m u empty empty = (least u, empty) := by
  simp [paintNext, empty_neighbors, no_front_right, empty_none]

private theorem paint_branch {n m : Nat} {a b c p q : USet n}
    (openU : someVertex (unpainted a b c) = true) (closed : someVertex (available m a) = false)
    (painted : paintNext m (unpainted a b c) b c = (p,q))
    (reject : properCover m a p q = false) : branchStep m (trial a b c) = trial a p q := by
  simp [branchStep, trial, openU, closed, painted, reject]

private theorem hub_closed {n : Nat} (hn : 4 ≤ n) :
    someVertex (available (pendantMask n) (hub n)) = false := by
  rw [hub_available_empty hn (hub n) hub_yes, empty_none]

private theorem first_step {n : Nat} (hn : 4 ≤ n) :
    branchStep (pendantMask n) (start n) = trial (hub n) empty empty := by
  have free0 : someVertex (unpainted (empty : USet n) empty empty) = true := has_full (by omega)
  have room0 : someVertex (available (pendantMask n) (empty : USet n)) = true := by
    rw [available_empty]
    exact has_full (by omega)
  have free1 : someVertex (unpainted (hub n) empty empty) = true :=
    someVertex_true.mpr ⟨⟨1, by omega⟩, by simp [free_yes, hub, empty]⟩
  simp [branchStep, start, trial, free0, room0, pendant_initial_first hn, open_cover free1]

private theorem second_step {n : Nat} (hn : 4 ≤ n) :
    branchStep (pendantMask n) (trial (hub n) empty empty) = trial (hub n) (ident 1) empty := by
  let u := unpainted (hub n) empty empty
  have free (v : Fin n) : u v = true ↔ v.val ≠ 0 := by
    simp [u, free_yes, hub, empty]
  have yes : someVertex u = true := someVertex_true.mpr
    ⟨⟨1, by omega⟩, (free _).mpr (by change (1 : Nat) ≠ 0; decide)⟩
  have root : least u = ident 1 := by
    apply least_at u (show 1 < n by omega) ((free _).mpr (by change (1 : Nat) ≠ 0; decide))
    intro v hv
    exact false_of_no fun h => (free v).mp h (by omega)
  have free2 : someVertex (unpainted (hub n) (ident 1) empty) = true :=
    someVertex_true.mpr ⟨⟨2, by omega⟩, by simp [free_yes, hub, ident, empty]⟩
  apply paint_branch yes (hub_closed hn) _ (open_cover free2)
  rw [paint_begin, root]

private theorem root_frontier {n : Nat} (hn : 4 ≤ n) :
    both (unpainted (hub n) (ident 1) empty) (neighbors (pendantMask n) (ident 1)) = otherTwo n := by
  let w : Fin n := ⟨1, by omega⟩
  have neighbor (v : Fin n) : neighbors (pendantMask n) (ident 1) v = true ↔
      adj (pendantMask n) v.val 1 = true := by
    change (someVertex fun y : Fin n => adj (pendantMask n) v.val y.val && ident 1 y) = true ↔ _
    rw [someVertex_true]
    simp only [Bool.and_eq_true, ident, decide_eq_true_eq]
    exact ⟨fun ⟨y, h, one⟩ => one ▸ h, fun h => ⟨w,h,rfl⟩⟩
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [both_yes, neighbor, pendant_adj v.isLt (show 1 < n by omega)]
  simp [free_yes, hub, ident, empty, otherTwo]; omega

private theorem third_step {n : Nat} (hn : 4 ≤ n) :
    branchStep (pendantMask n) (trial (hub n) (ident 1) empty) = late n 4 := by
  let u := unpainted (hub n) (ident 1) empty
  have yes : someVertex u = true := someVertex_true.mpr ⟨⟨2, by omega⟩,
    by simp [u, free_yes, hub, ident, empty]⟩
  have front : someVertex (otherTwo n) = true := someVertex_true.mpr ⟨⟨2, by omega⟩, by simp [otherTwo]⟩
  have filled4 : filled n 4 = ident 1 := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [filled, ident, decide_eq_true_eq]
    omega
  have paint : paintNext (pendantMask n) u (ident 1) empty = (ident 1, otherTwo n) := by
    have f : both u (neighbors (pendantMask n) (ident 1)) = otherTwo n := root_frontier hn
    simp [paintNext, f, empty_neighbors, no_front_right, front]
  rw [late, filled4]
  exact paint_branch yes (hub_closed hn) paint (triangle_clash hn _ _)

private theorem leaf_free {n t : Nat} (ht : 4 ≤ t) (v : Fin n) :
    unpainted (hub n) (filled n t) (otherTwo n) v = true ↔ t ≤ v.val := by
  simp only [free_yes, hub, filled, otherTwo, decide_eq_false_iff_not]
  omega

private theorem leaf_frontier_empty {n t : Nat} (ht : 4 ≤ t) (p : USet n)
    (notHub : ∀ v : Fin n, p v = true → v.val ≠ 0) :
    both (unpainted (hub n) (filled n t) (otherTwo n)) (neighbors (pendantMask n) p) = empty := by
  funext v
  apply false_of_no
  intro h
  obtain ⟨free, near⟩ := both_yes.mp h
  have leaf : 4 ≤ v.val := ht.trans ((leaf_free ht v).mp free)
  obtain ⟨w, hw⟩ := someVertex_true.mp near
  obtain ⟨edge, inside⟩ : adj (pendantMask n) v.val w.val = true ∧ p w = true := by
    simpa only [Bool.and_eq_true] using hw
  exact notHub w inside ((pendant_leaf v.isLt leaf w.val w.isLt).mp edge)

private theorem leaf_step {n t : Nat} (hn : 4 ≤ n) (ht : 4 ≤ t) (more : t < n) :
    branchStep (pendantMask n) (late n t) = late n (t+1) := by
  let u := unpainted (hub n) (filled n t) (otherTwo n)
  have yes : someVertex u = true := someVertex_true.mpr ⟨⟨t,more⟩, (leaf_free ht _).mpr (by rfl)⟩
  have leastLeaf : least u = ident t := by
    apply least_at u more ((leaf_free ht _).mpr (by rfl))
    intro v before
    exact false_of_no fun h => Nat.not_le_of_lt before ((leaf_free ht v).mp h)
  have toC : both u (neighbors (pendantMask n) (filled n t)) = empty := by
    apply leaf_frontier_empty ht
    intro v h
    simp only [filled, decide_eq_true_eq] at h
    omega
  have toB : both u (neighbors (pendantMask n) (otherTwo n)) = empty := by
    apply leaf_frontier_empty ht
    intro v h
    simp only [otherTwo, decide_eq_true_eq] at h
    omega
  have grow : either (filled n t) (ident t) = filled n (t+1) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [either_yes, filled, ident, decide_eq_true_eq]
    omega
  have paint : paintNext (pendantMask n) u (filled n t) (otherTwo n) = (filled n (t+1), otherTwo n) := by
    simp [paintNext, toC, toB, leastLeaf, empty_none, grow]
  exact paint_branch yes (hub_closed hn) paint (triangle_clash hn _ _)

private theorem after_triangle {n : Nat} (hn : 4 ≤ n) :
    branchSteps (pendantMask n) 3 (start n) = late n 4 := by
  simp only [branchSteps, first_step hn, second_step hn, third_step hn]

private theorem leaves_trace {n : Nat} (hn : 4 ≤ n) (k : Nat) (hk : 4 + k ≤ n) :
    branchSteps (pendantMask n) (3+k) (start n) = late n (4+k) := by
  induction k with
  | zero => exact after_triangle hn
  | succ k ih =>
    rw [show 3+(k+1) = (3+k)+1 by omega, branchSteps_add, ih (by omega)]
    exact leaf_step hn (by omega) (by omega)

/-- In the first trial, the triangle is painted in two waves and the leaves one by one. -/
theorem pendant_first_trial {n k : Nat} (hn : 4 ≤ n) (hk : 4+k ≤ n) :
    branchSteps (pendantMask n) (3+k) (start n) = late n (4+k) := leaves_trace hn k hk

/-- No reset is recorded before the initial trial has finished. -/
theorem pendant_before_first_reset {n t : Nat} (hn : 4 ≤ n) (ht : t < n) :
    (branchSteps (pendantMask n) t (start n)).triedBase = false := by
  rcases t with _ | _ | _ | k
  · rfl
  · simp only [branchSteps, first_step hn]
    rfl
  · simp only [branchSteps, first_step hn, second_step hn]
    rfl
  · have count : 4 + k ≤ n := by omega
    have clock : k + 1 + 1 + 1 = 3 + k := by omega
    rw [clock, leaves_trace hn k count]
    rfl

/-- For all sizes of the pendant family, the first failed trial resets at round n. -/
theorem pendant_first_reset {n : Nat} (hn : 4 ≤ n) :
    branchSteps (pendantMask n) n (start n) = ⟨true, hub n, hub n, empty, empty, empty, false⟩ := by
  have stage : branchSteps (pendantMask n) (n-1) (start n) = late n n := by
    have h := leaves_trace hn (n-4) (by omega)
    rwa [show 3+(n-4) = n-1 by omega, show 4+(n-4) = n by omega] at h
  have full : someVertex (unpainted (hub n) (filled n n) (otherTwo n)) = false :=
    noVertex.mpr fun v => false_of_no fun h => Nat.not_le_of_lt v.isLt ((leaf_free hn v).mp h)
  have reset : branchStep (pendantMask n) (late n n) = ⟨true, hub n, hub n, empty, empty, empty, false⟩ := by
    simp [branchStep, late, trial, full, proper_empty (pendantMask n) (by omega : 0 < n)]
  calc
    _ = branchSteps (pendantMask n) ((n-1)+1) (start n) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ = _ := by rw [branchSteps_add, stage]; exact reset

end EqualBench.VertexRound
