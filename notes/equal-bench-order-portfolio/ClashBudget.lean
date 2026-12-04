import SingleFrontier

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate

def clashes {n : Nat} (m : Nat) (a b c : USet n) : Bool :=
  someVertex (fun y => someVertex (fun x => adj m x.val y.val &&
    (((a x && a y) || (b x && b y)) || (c x && c y))))

private theorem clash_yes {n m : Nat} {a b c : USet n} : clashes m a b c = true ↔
    ∃ y x : Fin n, adj m x.val y.val = true ∧
      (((a x = true ∧ a y = true) ∨ (b x = true ∧ b y = true)) ∨ (c x = true ∧ c y = true)) := by
  simp only [clashes, someVertex_true, Bool.and_eq_true, Bool.or_eq_true]

theorem clashes_false {n m : Nat} {a b c : USet n} :
    clashes m a b c = false ↔ Independent m a ∧ Independent m b ∧ Independent m c := by
  constructor
  · intro h
    have avoid (x y : Fin n) (edge : adj m x.val y.val = true)
        (colored : (((a x = true ∧ a y = true) ∨ (b x = true ∧ b y = true)) ∨ (c x = true ∧ c y = true))) : False :=
      Bool.noConfusion (h.symm.trans (clash_yes.mpr ⟨y,x,edge,colored⟩))
    exact ⟨fun x y hx hy => false_of_no fun e => avoid x y e (Or.inl (Or.inl ⟨hx,hy⟩)),
      fun x y hx hy => false_of_no fun e => avoid x y e (Or.inl (Or.inr ⟨hx,hy⟩)),
      fun x y hx hy => false_of_no fun e => avoid x y e (Or.inr ⟨hx,hy⟩)⟩
  · rintro ⟨ha,hb,hc⟩
    apply false_of_no
    rintro yes
    obtain ⟨x,y,e, colored⟩ := clash_yes.mp yes
    rcases colored with (⟨ax,ay⟩ | ⟨bx,by'⟩) | ⟨cx,cy⟩
    · exact Bool.noConfusion ((ha y x ax ay).symm.trans e)
    · exact Bool.noConfusion ((hb y x bx by').symm.trans e)
    · exact Bool.noConfusion ((hc y x cx cy).symm.trans e)

theorem independent_empty {n : Nat} (m : Nat) : Independent m (empty (n := n)) :=
  fun _ _ bad _ => Bool.noConfusion bad

theorem no_clash_first {n m : Nat} {a : USet n} (good : Independent m a) : clashes m a empty empty = false :=
  clashes_false.mpr ⟨good, independent_empty m, independent_empty m⟩

theorem failed_clashes {n m : Nat} {a b c : USet n} (full : someVertex (unpainted a b c) = false)
    (no : properCover m a b c = false) : clashes m a b c = true := by
  change ((!someVertex (unpainted a b c)) && !clashes m a b c) = false at no
  cases e : clashes m a b c <;> simp [full, e] at no ⊢

theorem repaired_independent {n m : Nat} {base p : USet n} (good : Independent m base) :
    Independent m (repairStart m base (least p)) := by
  let s := least p
  let kept := both base (without (neighbors m s))
  have apart (x y : Fin n) (old : kept x = true) (seed : s y = true) : adj m x.val y.val = false := by
    apply false_of_no
    intro e
    have hit : neighbors m s x = true := someVertex_true.mpr ⟨y, by simp [e,seed]⟩
    have avoid := (both_yes.mp old).2
    simp [without, hit] at avoid
  intro x y hx hy
  rcases either_yes.mp hx with oldX | newX <;> rcases either_yes.mp hy with oldY | newY
  · exact good x y (both_yes.mp oldX).1 (both_yes.mp oldY).1
  · exact apart x y oldX newY
  · rw [adj_comm m x.val y.val]
    exact apart y x oldY newX
  · simp [least_unique newX newY, adj]

private theorem conflicting_new {n m : Nat} {u p d : USet n} (old : Independent m p)
    (none : wave m u p = empty) (inside : ∀ x, d x = true → u x = true)
    (bad : ¬ Independent m (either p d)) : ∃ x y, x ≠ y ∧ d x = true ∧ d y = true := by
  by_cases found : ∃ x y, x ≠ y ∧ d x = true ∧ d y = true
  · exact found
  · exfalso
    apply bad
    intro x y hx hy
    rcases either_yes.mp hx with oldX | newX <;> rcases either_yes.mp hy with oldY | newY
    · exact old x y oldX oldY
    · rw [adj_comm m x.val y.val]
      exact wave_no_edge none (inside y newY) oldX
    · exact wave_no_edge none (inside x newX) oldY
    · have eq : x = y := by
        by_contra different
        exact found ⟨x,y,different,newX,newY⟩
      simp [eq, adj]

private theorem count_two_lost {n : Nat} {old new : USet n} {x y : Fin n}
    (sub : ∀ v, new v = true → old v = true) (oldX : old x = true) (oldY : old y = true)
    (distinct : x ≠ y) (newX : new x = false) (newY : new y = false) :
    countVertices new + 1 < countVertices old := by
  let cut : USet n := fun v => old v && decide (v ≠ x)
  have dropX : countVertices cut < countVertices old := count_strict
    (fun v hv => (both_yes.mp (show both old (fun w => decide (w ≠ x)) v = true from hv)).1)
    ⟨x,oldX,by simp [cut]⟩
  have dropY : countVertices new < countVertices cut := by
    apply count_strict
    · intro v hv
      have diff : v ≠ x := by
        intro eq
        rw [eq, newX] at hv
        contradiction
      simp [cut, sub v hv, diff]
    · exact ⟨y,by simp [cut, oldY, distinct.symm],newY⟩
  omega

private theorem second_two {n : Nat} {a b c d : USet n} {x y : Fin n} (xy : x ≠ y)
    (oldX : unpainted a b c x = true) (oldY : unpainted a b c y = true)
    (dx : d x = true) (dy : d y = true) :
    countVertices (unpainted a (either b d) c) + 1 < countVertices (unpainted a b c) := by
  apply count_two_lost (old := unpainted a b c) (new := unpainted a (either b d) c)
    (fun _ h => (free_after_second.mp h).1) oldX oldY xy
  · exact false_of_no fun h => Bool.noConfusion ((free_after_second.mp h).2.symm.trans dx)
  · exact false_of_no fun h => Bool.noConfusion ((free_after_second.mp h).2.symm.trans dy)

private theorem third_two {n : Nat} {a b c d : USet n} {x y : Fin n} (xy : x ≠ y)
    (oldX : unpainted a b c x = true) (oldY : unpainted a b c y = true)
    (dx : d x = true) (dy : d y = true) :
    countVertices (unpainted a b (either c d)) + 1 < countVertices (unpainted a b c) := by
  apply count_two_lost (old := unpainted a b c) (new := unpainted a b (either c d))
    (fun _ h => (free_after_third.mp h).1) oldX oldY xy
  · exact false_of_no fun h => Bool.noConfusion ((free_after_third.mp h).2.symm.trans dx)
  · exact false_of_no fun h => Bool.noConfusion ((free_after_third.mp h).2.symm.trans dy)

-- If painting produces the first conflict, the conflicting pair is entirely new.
theorem paint_bonus {n m : Nat} {a b c : USet n} (one : SingleFront m a b c) (clean : clashes m a b c = false)
    (bad : clashes m a (paintNext m (unpainted a b c) b c).1
        (paintNext m (unpainted a b c) b c).2 = true) :
    countVertices (unpainted a (paintNext m (unpainted a b c) b c).1
        (paintNext m (unpainted a b c) b c).2) + 1 < countVertices (unpainted a b c) := by
  let u := unpainted a b c
  obtain ⟨ha,hb,hc⟩ := clashes_false.mp clean
  have second {added : USet n} (zero : wave m u b = empty) (inside : ∀ x, added x = true → u x = true)
      (h : clashes m a (either b added) c = true) :
      countVertices (unpainted a (either b added) c) + 1 < countVertices u := by
    have fails : ¬ Independent m (either b added) :=
      fun independent => Bool.noConfusion ((clashes_false.mpr ⟨ha,independent,hc⟩).symm.trans h)
    obtain ⟨x,y,xy,xnew,ynew⟩ := conflicting_new hb zero inside fails
    exact second_two xy (inside x xnew) (inside y ynew) xnew ynew
  have third {added : USet n} (zero : wave m u c = empty) (inside : ∀ x, added x = true → u x = true)
      (h : clashes m a b (either c added) = true) :
      countVertices (unpainted a b (either c added)) + 1 < countVertices u := by
    have fails : ¬ Independent m (either c added) :=
      fun independent => Bool.noConfusion ((clashes_false.mpr ⟨ha,hb,independent⟩).symm.trans h)
    obtain ⟨x,y,xy,xnew,ynew⟩ := conflicting_new hc zero inside fails
    exact third_two xy (inside x xnew) (inside y ynew) xnew ynew
  change clashes m a (paintNext m u b c).1 (paintNext m u b c).2 = true at bad
  change countVertices (unpainted a (paintNext m u b c).1 (paintNext m u b c).2) + 1 < countVertices u
  rcases paint_forms one with ⟨nothing, push⟩ | ⟨nothing, push⟩ | ⟨nothing, _, root⟩
  · rw [push] at bad ⊢
    exact second nothing (fun _ h => (both_yes.mp h).1) bad
  · rw [push] at bad ⊢
    exact third nothing (fun _ h => (both_yes.mp h).1) bad
  · rw [root] at bad ⊢
    exact second nothing (fun _ h => (least_yes.mp h).1) bad

theorem paint_budget {n m : Nat} {a b c : USet n} (one : SingleFront m a b c)
    (has : someVertex (unpainted a b c) = true) :
    let pair := paintNext m (unpainted a b c) b c
    countVertices (unpainted a pair.1 pair.2) + (clashes m a pair.1 pair.2).toNat <
      countVertices (unpainted a b c) + (clashes m a b c).toNat := by
  dsimp only
  have grows := painted_some (m := m) has
  cases old : clashes m a b c <;>
    cases new : clashes m a (paintNext m (unpainted a b c) b c).1 (paintNext m (unpainted a b c) b c).2 <;>
    simp [Bool.toNat]
  · exact grows
  · exact paint_bonus one old new
  · omega
  · exact grows

end EqualBench.VertexRound
