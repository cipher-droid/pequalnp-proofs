import ConvergenceMeasure

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate

def wave {n : Nat} (m : Nat) (u p : USet n) : USet n := both u (neighbors m p)

def SingleFront {n : Nat} (m : Nat) (a b c : USet n) : Prop :=
  wave m (unpainted a b c) b = empty ∨ wave m (unpainted a b c) c = empty

@[local simp] private theorem empty_left {n : Nat} (p : USet n) : either empty p = p := rfl

@[local simp] private theorem empty_right {n : Nat} (p : USet n) : either p empty = p := by
  funext v
  simp [either, empty]

theorem no_wave_from_empty {n m : Nat} (u : USet n) : wave m u empty = empty := by
  funext v
  have nn : neighbors m (empty (n := n)) v = false := noVertex.mpr fun x => by simp [empty]
  simp [wave, both, empty, nn]

theorem singleFront_empty {n : Nat} (m : Nat) (a : USet n) : SingleFront m a empty empty :=
  Or.inl (no_wave_from_empty _)

theorem wave_no_edge {n m : Nat} {u p : USet n} (h : wave m u p = empty)
    {x y : Fin n} (free : u x = true) (marked : p y = true) : adj m x.val y.val = false := by
  apply false_of_no
  intro e
  have yes : wave m u p x = true := both_yes.mpr ⟨free, someVertex_true.mpr ⟨y, by simp [e, marked]⟩⟩
  rw [h] at yes
  exact Bool.noConfusion yes

theorem paint_forms {n m : Nat} {a b c : USet n} (h : SingleFront m a b c) :
    let u := unpainted a b c
    let fromB := wave m u b
    let fromC := wave m u c
    (fromB = empty ∧ paintNext m u b c = (either b fromC, c)) ∨
    (fromC = empty ∧ paintNext m u b c = (b, either c fromB)) ∨
    (fromB = empty ∧ fromC = empty ∧ paintNext m u b c = (either b (least u), c)) := by
  dsimp only
  let u := unpainted a b c
  let f := wave m u b
  let g := wave m u c
  change (f = empty ∧ paintNext m u b c = (either b g, c)) ∨
    (g = empty ∧ paintNext m u b c = (b, either c f)) ∨
    (f = empty ∧ g = empty ∧ paintNext m u b c = (either b (least u), c))
  have eq : paintNext m u b c = (either b (either g (if someVertex (either f g) then empty else least u)),
      either c f) := rfl
  rw [eq]
  have neither (hf : f = empty) (hg : g = empty) :
      (either b (either g (if someVertex (either f g) then empty else least u)), either c f) =
        (either b (least u), c) := by
    rw [hf,hg]
    simp [empty_none]
  rcases h with hf | hg
  · change f = empty at hf
    cases nz : someVertex g with
    | false =>
      have hg := empty_of_none nz
      exact Or.inr (Or.inr ⟨hf,hg,neither hf hg⟩)
    | true =>
      refine Or.inl ⟨hf, ?_⟩
      rw [hf]
      simp [nz]
  · change g = empty at hg
    cases nz : someVertex f with
    | false =>
      have hf := empty_of_none nz
      exact Or.inr (Or.inr ⟨hf,hg,neither hf hg⟩)
    | true =>
      refine Or.inr (Or.inl ⟨hg, ?_⟩)
      rw [hg]
      simp [nz]

theorem free_after_second {n : Nat} {a b c d : USet n} {v : Fin n} :
    unpainted a (either b d) c v = true ↔ unpainted a b c v = true ∧ d v = false := by
  simp only [free_yes, either, Bool.or_eq_false_iff]
  tauto

theorem free_after_third {n : Nat} {a b c d : USet n} {v : Fin n} :
    unpainted a b (either c d) v = true ↔ unpainted a b c v = true ∧ d v = false := by
  simp only [free_yes, either, Bool.or_eq_false_iff, and_assoc]

theorem paint_singleFront {n m : Nat} {a b c : USet n} (h : SingleFront m a b c) :
    SingleFront m a (paintNext m (unpainted a b c) b c).1 (paintNext m (unpainted a b c) b c).2 := by
  let u := unpainted a b c
  let f := wave m u b
  let g := wave m u c
  have afterB {added : USet n} (absorb : ∀ v, g v = true → added v = true) :
      wave m (unpainted a (either b added) c) c = empty := by
    funext v
    apply false_of_no
    intro hits
    obtain ⟨free, atC⟩ := both_yes.mp hits
    obtain ⟨was, notAdded⟩ := free_after_second.mp free
    have yes := absorb v (both_yes.mpr ⟨was, atC⟩)
    rw [notAdded] at yes
    contradiction
  have afterC {added : USet n} (absorb : ∀ v, f v = true → added v = true) :
      wave m (unpainted a b (either c added)) b = empty := by
    funext v
    apply false_of_no
    intro hits
    obtain ⟨free, atB⟩ := both_yes.mp hits
    obtain ⟨was, notAdded⟩ := free_after_third.mp free
    have yes := absorb v (both_yes.mpr ⟨was, atB⟩)
    rw [notAdded] at yes
    contradiction
  change SingleFront m a (paintNext m u b c).1 (paintNext m u b c).2
  rcases paint_forms h with ⟨_, push⟩ | ⟨_, push⟩ | ⟨_, noC, root⟩
  · rw [push]
    exact Or.inr (afterB fun _ yes => yes)
  · rw [push]
    exact Or.inl (afterC fun _ yes => yes)
  · rw [root]
    change g = empty at noC
    exact Or.inr (afterB fun v yes => Bool.noConfusion ((congrFun noC v).symm.trans yes))

end EqualBench.VertexRound
