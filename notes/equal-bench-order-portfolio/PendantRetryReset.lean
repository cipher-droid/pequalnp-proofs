import PendantRetryGrowth

namespace EqualBench.VertexRound.PendantRetry

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio

private def otherTwo (n r : Nat) : USet n := fun v => decide (0 < v.val ∧ v.val < 4 ∧ v.val ≠ r)

@[local simp] private theorem empty_union {n : Nat} (a : USet n) : either empty a = a := rfl

@[local simp] private theorem union_empty {n : Nat} (a : USet n) : either a empty = a := by
  funext v
  simp [either, empty]

private theorem wing_nonempty {n r : Nat} (hn : 4 ≤ n) (small : r < 4) : someVertex (wing n r) = true :=
  someVertex_true.mpr ⟨⟨r, by omega⟩, by simp [wing]⟩

private theorem wing_closed {n r : Nat} (hn : 4 ≤ n) (pos : 0 < r) (small : r < 4) :
    someVertex (available (pendantMask n) (wing n r)) = false := by
  rw [wing_room hn pos small _ (by simp [wing]) (fun _ h => h)]
  apply noVertex.mpr
  intro v
  simp [both, without]

private theorem rest_free {n r : Nat} : unpainted (wing n r) (hub n) empty = otherTwo n r := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [free_yes, wing, hub, otherTwo, empty]
  omega

private theorem core_edge {n : Nat} {x y : Fin n} (smallX : x.val < 4) (smallY : y.val < 4)
    (different : x.val ≠ y.val) : adj (pendantMask n) x.val y.val = true :=
  (pendant_adj x.isLt y.isLt).mpr ⟨different, Or.inl ⟨smallX,smallY⟩⟩

private theorem rest_adjacent {n r : Nat} (hn : 4 ≤ n) (pos : 0 < r) (small : r < 4) :
    ∃ x y : Fin n, otherTwo n r x = true ∧ otherTwo n r y = true ∧ adj (pendantMask n) x.val y.val = true := by
  let p : Fin n := ⟨1, by omega⟩
  let q : Fin n := ⟨2, by omega⟩
  let s : Fin n := ⟨3, by omega⟩
  have cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases cases with rfl | rfl | rfl
  · exact ⟨q, s, rfl, rfl, core_edge (by change 2 < 4; decide) (by change 3 < 4; decide)
      (by change (2 : Nat) ≠ 3; decide)⟩
  · exact ⟨p, s, rfl, rfl, core_edge (by change 1 < 4; decide) (by change 3 < 4; decide)
      (by change (1 : Nat) ≠ 3; decide)⟩
  · exact ⟨p, q, rfl, rfl, core_edge (by change 1 < 4; decide) (by change 2 < 4; decide)
      (by change (1 : Nat) ≠ 2; decide)⟩

private theorem rest_wave {n r : Nat} (hn : 4 ≤ n) :
    wave (pendantMask n) (otherTwo n r) (hub n) = otherTwo n r := by
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [wave, both_yes]
  refine ⟨And.left, fun inside => ⟨inside, ?_⟩⟩
  have nz : v.val ≠ 0 := by
    simp only [otherTwo, decide_eq_true_eq] at inside
    omega
  refine someVertex_true.mpr ⟨⟨0, by omega⟩, ?_⟩
  have edge : adj (pendantMask n) v.val 0 = true := by
    rw [adj_comm]
    exact hub_adjacent hn nz
  simp [edge, hub]

private theorem no_space_left {n r : Nat} : unpainted (wing n r) (hub n) (otherTwo n r) = empty := by
  funext v
  apply false_of_no
  simp [free_yes, wing, hub, otherTwo]
  omega

private theorem clash_done {n r : Nat} (hn : 4 ≤ n) (pos : 0 < r) (small : r < 4) :
    properCover (pendantMask n) (wing n r) (hub n) (otherTwo n r) = false := by
  obtain ⟨p,q,hp,hq,edge⟩ := rest_adjacent hn pos small
  have bad : clashes (pendantMask n) (wing n r) (hub n) (otherTwo n r) = true := by
    apply true_of_not_false
    intro clean
    exact Bool.noConfusion (edge.symm.trans ((clashes_false.mp clean).2.2 p q hp hq))
  change ((!someVertex (unpainted (wing n r) (hub n) (otherTwo n r))) && !clashes (pendantMask n)
    (wing n r) (hub n) (otherTwo n r)) = false
  simp [bad]

private theorem paint1 {n k r : Nat} (hn : 4 ≤ n) (pos : 0 < r) (small : r < 4) :
    branchStep (pendantMask n) (retryState n k (wing n r) empty empty) =
      retryState n k (wing n r) (hub n) empty := by
  let u := unpainted (wing n r) empty empty
  have atZero : u ⟨0, by omega⟩ = true := by simp [u, free_yes, wing, empty, Nat.ne_of_lt pos]
  have hasU : someVertex u = true := someVertex_true.mpr ⟨⟨0, by omega⟩,atZero⟩
  have root : least u = hub n := least_at u (show 0 < n by omega) atZero (fun v h => (Nat.not_lt_zero v.val h).elim)
  obtain ⟨p,_,hp,_,_⟩ := rest_adjacent hn pos small
  have rem : someVertex (unpainted (wing n r) (hub n) empty) = true := by
    rw [rest_free]
    exact someVertex_true.mpr ⟨p,hp⟩
  have reject : properCover (pendantMask n) (wing n r) (hub n) empty = false := open_cover rem
  simp [branchStep, retryState, show someVertex (unpainted (wing n r) empty empty) = true from hasU,
    wing_nonempty hn small, wing_closed hn pos small, paint_begin, show least (unpainted (wing n r) empty empty) = hub n from root,
    reject]

private theorem paint2 {n k r : Nat} (hn : 4 ≤ n) (pos : 0 < r) (small : r < 4) :
    branchStep (pendantMask n) (retryState n k (wing n r) (hub n) empty) =
      retryState n k (wing n r) (hub n) (otherTwo n r) := by
  obtain ⟨p,_,hp,_,_⟩ := rest_adjacent hn pos small
  have front : someVertex (otherTwo n r) = true := someVertex_true.mpr ⟨p,hp⟩
  have paint : paintNext (pendantMask n) (otherTwo n r) (hub n) empty = (hub n, otherTwo n r) := by
    have yes := rest_wave (r := r) hn
    have no := no_wave_from_empty (m := pendantMask n) (otherTwo n r)
    unfold wave at yes no
    simp [paintNext, yes, no, front]
  simp [branchStep, retryState, rest_free, front, wing_nonempty hn small, wing_closed hn pos small,
    paint, clash_done hn pos small]

private theorem reset_after_clash {n k r : Nat} (hn : 4 ≤ n) (hk : k < n) :
    branchStep (pendantMask n) (retryState n k (wing n r) (hub n) (otherTwo n r)) = resetState n (k+1) := by
  simp [branchStep, retryState, resetState, no_space_left, empty_none, least_untried hk, prefix_add,
    proper_empty (pendantMask n) (by omega : 0 < n)]

/-- At local time `n-1`, the attempted two-coloring of the triangle has failed. -/
theorem retry_before_reset {n k : Nat} (hn : 4 ≤ n) (pos : 0 < k) (hk : k < n) :
    ∃ r, branchSteps (pendantMask n) (n-1) (resetState n k) = retryState n k (wing n r) (hub n) (otherTwo n r) := by
  obtain ⟨r,positive,small,stage⟩ := retry_grown hn pos hk
  refine ⟨r, ?_⟩
  rw [show n-1 = (n-3)+2 by omega, branchSteps_add, stage]
  simp only [branchSteps, paint1 hn positive small, paint2 hn positive small]

/-- Every nonhub retry uses exactly `n` rounds, including its reset. -/
theorem retry_reset {n k : Nat} (hn : 4 ≤ n) (pos : 0 < k) (hk : k < n) :
    branchSteps (pendantMask n) n (resetState n k) = resetState n (k+1) := by
  obtain ⟨r,stage⟩ := retry_before_reset hn pos hk
  calc
    _ = branchSteps (pendantMask n) ((n-1)+1) (resetState n k) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ = _ := by rw [branchSteps_add, stage]; exact reset_after_clash hn hk

end EqualBench.VertexRound.PendantRetry
