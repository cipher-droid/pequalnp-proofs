import Mathlib.Data.Fintype.Sum

namespace EqualBench.CliqueGlue

def ColorableOn {V : Type*} (edge : V → V → Prop) (s : Set V) (k : Nat) : Prop :=
  ∃ color : V → Fin k, ∀ u ∈ s, ∀ v ∈ s, edge u v → color u ≠ color v

private theorem align {V : Type*} {k : Nat} {s : Set V} {left right : V → Fin k}
    (lInj : Set.InjOn left s) (rInj : Set.InjOn right s) :
    ∃ ren : Fin k → Fin k, Function.Injective ren ∧ ∀ v ∈ s, ren (right v) = left v := by
  classical
  let t := right '' s
  let f (i : Fin k) : Fin k := if h : i ∈ t then left (Classical.choose h) else i
  have map_match (v : V) (hv : v ∈ s) : f (right v) = left v := by
    have h : right v ∈ t := ⟨v, hv, rfl⟩
    have pick : Classical.choose h ∈ s ∧ right (Classical.choose h) = right v := Classical.choose_spec h
    simpa only [f, dite_eq_left h] using congrArg left (rInj pick.1 hv pick.2)
  have inj : Set.InjOn f t := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ eq
    rw [map_match u hu, map_match v hv] at eq
    exact congrArg right (lInj hu hv eq)
  have to_all : t.MapsTo f (Finset.univ : Finset (Fin k)) := fun _ _ => Finset.mem_univ _
  obtain ⟨p, aligned⟩ := to_all.exists_equiv_extend_of_card_eq (by rw [Finset.card_univ]) inj
  refine ⟨fun i => (p i).val, fun _ _ eq => p.injective (Subtype.ext eq), ?_⟩
  intro v hv
  exact (aligned (right v) ⟨v, hv, rfl⟩).trans (map_match v hv)

-- A clique interface pins distinct color names, which can be aligned by relabeling colours.
theorem colorable_union_iff {V : Type*} (edge : V → V → Prop) (k : Nat) (left right : Set V)
    (symm : ∀ {u v}, edge u v → edge v u)
    (separation : ∀ u ∈ left, ∀ v ∈ right, u ∉ right → v ∉ left → ¬ edge u v)
    (clique : ∀ u ∈ left ∩ right, ∀ v ∈ left ∩ right, u ≠ v → edge u v) :
    ColorableOn edge (left ∪ right) k ↔ ColorableOn edge left k ∧ ColorableOn edge right k := by
  constructor
  · rintro ⟨c, ok⟩
    exact ⟨⟨c, fun u hu v hv => ok u (Or.inl hu) v (Or.inl hv)⟩,
      ⟨c, fun u hu v hv => ok u (Or.inr hu) v (Or.inr hv)⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    classical
    have injA : Set.InjOn a (left ∩ right) := by
      intro u hu v hv eq
      by_contra ne
      exact ha u hu.1 v hv.1 (clique u hu v hv ne) eq
    have injB : Set.InjOn b (left ∩ right) := by
      intro u hu v hv eq
      by_contra ne
      exact hb u hu.2 v hv.2 (clique u hu v hv ne) eq
    obtain ⟨ren, ri, agree⟩ := align injA injB
    let c (v : V) : Fin k := if v ∈ left then a v else ren (b v)
    have left_agrees (v : V) (hv : v ∈ left) : c v = a v := by simp [c, hv]
    have right_agrees (v : V) (hv : v ∈ right) : c v = ren (b v) := by
      by_cases l : v ∈ left
      · rw [left_agrees v l, agree v ⟨l, hv⟩]
      · simp [c, l]
    have properL (u v : V) (hu : u ∈ left) (hv : v ∈ left) (e : edge u v) : c u ≠ c v := by
      rw [left_agrees u hu, left_agrees v hv]
      exact ha u hu v hv e
    have properR (u v : V) (hu : u ∈ right) (hv : v ∈ right) (e : edge u v) : c u ≠ c v := by
      rw [right_agrees u hu, right_agrees v hv]
      exact fun eq => hb u hu v hv e (ri eq)
    refine ⟨c, ?_⟩
    intro u hu v hv e
    rcases hu with ul | ur
    · by_cases vl : v ∈ left
      · exact properL u v ul vl e
      · have vr : v ∈ right := hv.resolve_left vl
        by_cases ur : u ∈ right
        · exact properR u v ur vr e
        · exact (separation u ul v vr ur vl e).elim
    · by_cases vr : v ∈ right
      · exact properR u v ur vr e
      · have vl : v ∈ left := hv.resolve_right vr
        by_cases ul : u ∈ left
        · exact properL u v ul vl e
        · exact (separation v vl u ur vr ul (symm e)).elim

end EqualBench.CliqueGlue
