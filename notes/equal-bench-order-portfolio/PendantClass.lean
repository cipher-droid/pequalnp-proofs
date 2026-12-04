import PendantMask
import FirstTrialSets

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio

private theorem present_neighbor {n m : Nat} {a : USet n}
    (closed : someVertex (available m a) = false) {v : Fin n} (out : a v = false) :
    ∃ u, a u = true ∧ adj m v.val u.val = true := by
  have none := noVertex.mp closed v
  have seen : neighbors m a v = true := by
    cases e : neighbors m a v
    · simp [available, without, either, out, e] at none
    · rfl
  obtain ⟨u, hu⟩ := someVertex_true.mp seen
  have h : adj m v.val u.val = true ∧ a u = true := by
    simpa only [Bool.and_eq_true] using hu
  exact ⟨u, h.2, h.1⟩

private theorem hub_edge {n : Nat} (hn : 4 ≤ n) (v : Fin n) (h : v.val ≠ 0) :
    adj (pendantMask n) 0 v.val = true := by
  apply (pendant_adj (by omega) v.isLt).mpr
  refine ⟨Ne.symm h, ?_⟩
  by_cases small : v.val < 4
  · exact Or.inl ⟨by decide, small⟩
  · exact Or.inr (Or.inl ⟨rfl, by omega⟩)

private theorem core_edge {n : Nat} {x y : Fin n} (hx : x.val < 4) (hy : y.val < 4) (different : x ≠ y) :
    adj (pendantMask n) x.val y.val = true :=
  (pendant_adj x.isLt y.isLt).mpr ⟨fun e => different (Fin.ext e), Or.inl ⟨hx,hy⟩⟩

/-- The maximal first classes are the hub alone, or a nonhub clique vertex and all leaves. -/
theorem pendant_maximal_shape {n : Nat} (hn : 4 ≤ n) (a : USet n)
    (independent : Independent (pendantMask n) a) (closed : someVertex (available (pendantMask n) a) = false) :
    (∀ v : Fin n, a v = true ↔ v.val = 0) ∨
      ∃ u : Fin n, 0 < u.val ∧ u.val < 4 ∧ ∀ v : Fin n, a v = true ↔ v = u ∨ 4 ≤ v.val := by
  let z : Fin n := ⟨0, by omega⟩
  have ifzero {v : Fin n} (e : v.val = 0) : v = z := Fin.ext e
  cases hub : a z with
  | true =>
    left
    intro v
    constructor
    · intro inside
      by_contra nonzero
      have e := hub_edge hn v nonzero
      have notAdj := independent z v hub inside
      exact Bool.noConfusion (notAdj.symm.trans e)
    · intro e
      rw [ifzero e]
      exact hub
  | false =>
    have nonzero {v : Fin n} (inside : a v = true) : 0 < v.val := by
      by_contra nonpos
      have e := ifzero (v := v) (by omega)
      rw [e, hub] at inside
      contradiction
    let one : Fin n := ⟨1, by omega⟩
    have hitCore : ∃ u : Fin n, a u = true ∧ 0 < u.val ∧ u.val < 4 := by
      cases oneIn : a one with
      | true => exact ⟨one, oneIn, by change (0 : Nat) < 1; decide, by change (1 : Nat) < 4; decide⟩
      | false =>
        obtain ⟨u, inU, neighbor⟩ := present_neighbor closed oneIn
        have hu := nonzero inU
        have adjRule := (pendant_adj one.isLt u.isLt).mp neighbor
        have core : u.val < 4 := by
          rcases adjRule.2 with ⟨_, small⟩ | ⟨oneZero, _⟩ | ⟨uZero, _⟩
          · exact small
          · exact (by contradiction)
          · omega
        exact ⟨u,inU,hu,core⟩
    obtain ⟨u,inU,hu,smallU⟩ := hitCore
    right
    refine ⟨u,hu,smallU,?_⟩
    intro v
    constructor
    · intro inV
      by_cases leaf : 4 ≤ v.val
      · exact Or.inr leaf
      · left
        by_contra distinct
        have e := core_edge (show v.val < 4 by omega) smallU distinct
        exact Bool.noConfusion ((independent v u inV inU).symm.trans e)
    · rintro (rfl | leaf)
      · exact inU
      · cases inV : a v with
        | true => rfl
        | false =>
          obtain ⟨w, inW, connected⟩ := present_neighbor closed inV
          have e : w.val = 0 := (pendant_leaf v.isLt leaf w.val w.isLt).mp connected
          exact (Nat.ne_of_gt (nonzero inW) e).elim

/-- Outside a maximal first class, the only remaining edges are between clique vertices. -/
theorem pendant_remainder_edges {n : Nat} (hn : 4 ≤ n) (a : USet n)
    (independent : Independent (pendantMask n) a) (closed : someVertex (available (pendantMask n) a) = false)
    {x y : Fin n} (hx : a x = false) (hy : a y = false) :
    adj (pendantMask n) x.val y.val = true ↔ x.val ≠ y.val ∧ x.val < 4 ∧ y.val < 4 := by
  rw [pendant_adj x.isLt y.isLt]
  refine ⟨?_, fun h => ⟨h.1, Or.inl h.2⟩⟩
  rintro ⟨ne, small | x0 | y0⟩
  · exact ⟨ne, small⟩
  all_goals
    exfalso
    rcases pendant_maximal_shape hn a independent closed with hub | ⟨u,_,_,rest⟩
    · first | exact Bool.noConfusion (hx.symm.trans ((hub x).mpr x0.1)) |
        exact Bool.noConfusion (hy.symm.trans ((hub y).mpr y0.1))
    · first | exact Bool.noConfusion (hy.symm.trans ((rest y).mpr (Or.inr x0.2))) |
        exact Bool.noConfusion (hx.symm.trans ((rest x).mpr (Or.inr y0.2)))

end EqualBench.VertexRound
