import FirstTrialSets

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate

private theorem switched_ne (a b k : Bool) (hne : a ≠ b) : (a != k) ≠ (b != k) := by
  cases a <;> cases b <;> cases k <;> simp_all

private theorem vertex_frontier {n m : Nat} {u p : USet n} {x y : Fin n}
    (xfree : u x = true) (painted : p y = true) (edge : adj m x.val y.val = true) :
    both u (neighbors m p) x = true :=
  both_yes.mpr ⟨xfree, someVertex_true.mpr ⟨y, by simp [edge, painted]⟩⟩

-- A paint step preserves an orientation of the bipartite remainder. If there is
-- no frontier, no edge joins a painted vertex to an unpainted one, so the colors
-- on the whole unpainted set can be swapped to orient its newly chosen root.
theorem paint_oriented {n m : Nat} {a b c : USet n} (old : Oriented m a b c)
    (uncovered : someVertex (unpainted a b c) = true) :
    Oriented m a (paintNext m (unpainted a b c) b c).1 (paintNext m (unpainted a b c) b c).2 := by
  obtain ⟨f, proper, colorB, colorC⟩ := old.coloring
  let u := unpainted a b c
  let toC := both u (neighbors m b)
  let toB := both u (neighbors m c)
  have free_out (v : Fin n) (hv : u v = true) : a v = false := (free_yes.mp hv).1
  have cross_toB (v : Fin n) (hv : toB v = true) : f v = false := by
    obtain ⟨free, seen⟩ := both_yes.mp hv
    obtain ⟨y, hy⟩ := someVertex_true.mp seen
    simp only [Bool.and_eq_true] at hy
    obtain ⟨e, yc⟩ := hy
    exact opposite_false (proper v y (free_out v free) (old.outsideC y yc) e) (colorC y yc)
  have cross_toC (v : Fin n) (hv : toC v = true) : f v = true := by
    obtain ⟨free, seen⟩ := both_yes.mp hv
    obtain ⟨y, hy⟩ := someVertex_true.mp seen
    simp only [Bool.and_eq_true] at hy
    obtain ⟨e, yb⟩ := hy
    exact opposite_true (proper v y (free_out v free) (old.outsideB y yb) e) (colorB y yb)
  have outToB (v : Fin n) (h : toB v = true) : a v = false := free_out v (both_yes.mp h).1
  have outToC (v : Fin n) (h : toC v = true) : a v = false := free_out v (both_yes.mp h).1
  have cOutside (v : Fin n) (h : either c toC v = true) : a v = false :=
    (either_yes.mp h).elim (old.outsideC v) (outToC v)
  by_cases front : someVertex (either toC toB) = true
  · have simple : paintNext m u b c = (either b toB, either c toC) := by
      unfold paintNext
      change (either b (either toB (if someVertex (either toC toB) then empty else least u)),
        either c toC) = _
      simp only [ite_eq_left front]
      congr 1
      funext v
      simp [either, empty]
    change Oriented m a (paintNext m u b c).1 (paintNext m u b c).2
    rw [simple]
    exact ⟨fun v hv => (either_yes.mp hv).elim (old.outsideB v) (outToB v), cOutside,
      ⟨f, proper, fun v hv => (either_yes.mp hv).elim (colorB v) (cross_toB v),
        fun v hv => (either_yes.mp hv).elim (colorC v) (cross_toC v)⟩⟩
  · have absent : someVertex (either toC toB) = false := by
      cases h : someVertex (either toC toB)
      · rfl
      · exact (front h).elim
    have noC (v : Fin n) : toC v = false := by
      have h := noVertex.mp absent v
      simpa only [either, Bool.or_eq_false_iff] using (Bool.or_eq_false_iff.mp h).1
    have noB (v : Fin n) : toB v = false := by
      have h := noVertex.mp absent v
      exact (Bool.or_eq_false_iff.mp h).2
    have simplified : paintNext m u b c = (either b (least u), c) := by
      unfold paintNext
      change (either b (either toB (if someVertex (either toC toB) then empty else least u)),
        either c toC) = _
      simp only [absent, Bool.false_eq_true, ite_false]
      have nb : toB = empty := funext noB
      have nc : toC = empty := funext noC
      rw [nb, nc]
      congr 1; funext v; simp [either, empty]
    obtain ⟨r, hr⟩ := least_exists uncovered
    let g (x : Fin n) : Bool := if u x then f x != f r else f x
    have no_cross (x y : Fin n) (ay : a y = false)
        (xopen : u x = true) (yclosed : u y = false) (e : adj m x.val y.val = true) : False := by
      by_cases cb : b y = true
      · exact Bool.noConfusion ((noC x).symm.trans (vertex_frontier xopen cb e))
      · cases hy : c y
        · have yb : b y = false := by cases hb : b y <;> simp_all
          have : u y = true := free_yes.mpr ⟨ay, yb, hy⟩
          rw [yclosed] at this
          contradiction
        · exact Bool.noConfusion ((noB x).symm.trans (vertex_frontier xopen hy e))
    change Oriented m a (paintNext m u b c).1 (paintNext m u b c).2
    rw [simplified]
    refine ⟨fun x hx => (either_yes.mp hx).elim (old.outsideB x) (fun h => free_out x (least_yes.mp h).1),
      old.outsideC, ⟨g, ?_, ?_, ?_⟩⟩
    · intro x y ax ay e
      cases xu : u x <;> cases yu : u y
      · simpa [g, xu, yu] using proper x y ax ay e
      · exact (no_cross y x ax yu xu ((adj_comm m y.val x.val).trans e)).elim
      · exact (no_cross x y ay xu yu e).elim
      · simpa [g, xu, yu] using switched_ne (f x) (f y) (f r) (proper x y ax ay e)
    · intro x hb
      rcases either_yes.mp hb with prev | chosen
      · have xfree : u x = false := by
          change unpainted a b c x = false
          simp [unpainted, without, either, prev]
        simpa [g, xfree] using colorB x prev
      · have eq : x = r := least_unique chosen hr
        have rfree : u r = true := (least_yes.mp hr).1
        simp [g, eq, rfree]
    · intro x hx
      change c x = true at hx
      have xfree : u x = false := by
        change unpainted a b c x = false
        simp [unpainted, without, either, hx]
      simpa [g, xfree] using colorC x hx

-- Coloring the remainder either grows a frontier or selects its least vertex.
theorem paint_progress {n m : Nat} {u b c : USet n} (has : someVertex u = true) :
    ∃ v, u v = true ∧ ((paintNext m u b c).1 v = true ∨ (paintNext m u b c).2 v = true) := by
  let toC := both u (neighbors m b)
  let toB := both u (neighbors m c)
  by_cases front : someVertex (either toC toB) = true
  · obtain ⟨v, inFront⟩ := someVertex_true.mp front
    rcases either_yes.mp inFront with inC | inB
    · exact ⟨v, (both_yes.mp inC).1, Or.inr (either_yes.mpr (Or.inr inC))⟩
    · refine ⟨v, (both_yes.mp inB).1, Or.inl (either_yes.mpr (Or.inr ?_))⟩
      exact either_yes.mpr (Or.inl inB)
  · obtain ⟨v, leastFree⟩ := least_exists has
    refine ⟨v, (least_yes.mp leastFree).1, Or.inl (either_yes.mpr (Or.inr (either_yes.mpr (Or.inr ?_))))⟩
    change (if someVertex (either toC toB) = true then empty else least u) v = true
    rw [ite_eq_right front]
    exact leastFree

theorem paint_keeps {n m : Nat} {u b c : USet n} (v : Fin n) :
    (b v = true → (paintNext m u b c).1 v = true) ∧
    (c v = true → (paintNext m u b c).2 v = true) :=
  ⟨fun h => either_yes.mpr (Or.inl h), fun h => either_yes.mpr (Or.inl h)⟩

end EqualBench.VertexRound
