import FirstTrialPaint

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate

private def members {n : Nat} (s : USet n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => s v = true)

def countVertices {n : Nat} (s : USet n) : Nat := (members s).card

private theorem member_iff {n : Nat} {s : USet n} {v : Fin n} : v ∈ members s ↔ s v = true := by
  simp [members]

theorem count_le {n : Nat} (s : USet n) : countVertices s ≤ n := by
  simpa [countVertices, Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ (members s))

theorem count_full {n : Nat} : countVertices (fun _ : Fin n => true) = n := by
  simp [countVertices, members]

theorem count_pos {n : Nat} {s : USet n} (haveSome : someVertex s = true) : 0 < countVertices s := by
  obtain ⟨v, hv⟩ := someVertex_true.mp haveSome
  exact Finset.card_pos.mpr ⟨v, member_iff.mpr hv⟩

theorem count_strict {n : Nat} {a b : USet n}
    (less : ∀ v, a v = true → b v = true) (difference : ∃ v, b v = true ∧ a v = false) :
    countVertices a < countVertices b := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => member_iff.mpr (less v (member_iff.mp hv)), ?_⟩
  intro eq
  obtain ⟨v, bv, av⟩ := difference
  have mem : v ∈ members b := member_iff.mpr bv
  rw [← eq] at mem
  have yes := member_iff.mp mem
  rw [av] at yes
  contradiction

theorem empty_none (n : Nat) : someVertex (empty (n := n)) = false := noVertex.mpr fun _ => rfl

theorem empty_of_none {n : Nat} {p : USet n} (h : someVertex p = false) : p = empty :=
  funext (noVertex.mp h)

theorem false_of_no {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

theorem true_of_not_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

theorem has_full {n : Nat} (pos : 0 < n) : someVertex (fun _ : Fin n => true) = true :=
  someVertex_true.mpr ⟨⟨0,pos⟩, rfl⟩

theorem available_empty {n : Nat} (m : Nat) : available m (empty (n := n)) = fun _ => true := by
  have none : neighbors m (empty (n := n)) = empty := by
    funext x
    apply noVertex.mpr
    intro y
    simp [empty]
  rw [available, none]
  rfl

theorem proper_empty {n : Nat} (m : Nat) (pos : 0 < n) : properCover m (empty (n := n)) empty empty = false := by
  have nonempty : someVertex (unpainted (empty (n := n)) empty empty) = true := has_full pos
  simp [properCover, nonempty]

theorem old_of_union_false {n : Nat} {a b : USet n} {v : Fin n} (h : either a b v = false) : a v = false :=
  (Bool.or_eq_false_iff.mp h).1

theorem grew_union {n : Nat} {a : USet n} {m : Nat} (space : someVertex (available m a) = true) :
    countVertices (unpainted (either a (least (available m a))) empty empty) <
      countVertices (unpainted a empty empty) := by
  apply count_strict
  · intro v hv
    exact free_yes.mpr ⟨old_of_union_false (free_yes.mp hv).1, rfl, rfl⟩
  · obtain ⟨v, added⟩ := least_exists space
    have old := (no_room.mp (least_yes.mp added).1).1
    refine ⟨v, free_yes.mpr ⟨old, rfl,rfl⟩, false_of_no ?_⟩
    intro free
    have yes : either a (least (available m a)) v = true := either_yes.mpr (Or.inr added)
    rw [(free_yes.mp free).1] at yes
    contradiction

theorem painted_some {n : Nat} {m : Nat} {a b c : USet n}
    (openVertices : someVertex (unpainted a b c) = true) :
    countVertices (unpainted a (paintNext m (unpainted a b c) b c).1
        (paintNext m (unpainted a b c) b c).2) < countVertices (unpainted a b c) := by
  let u := unpainted a b c
  apply count_strict
  · intro v hv
    obtain ⟨ha, hb, hc⟩ := free_yes.mp hv
    have kb := (paint_keeps (m := m) (u := u) (b := b) (c := c) v).1
    have kc := (paint_keeps (m := m) (u := u) (b := b) (c := c) v).2
    refine free_yes.mpr ⟨ha, false_of_no ?_, false_of_no ?_⟩
    · intro byes
      exact Bool.noConfusion ((kb byes).symm.trans hb)
    · intro cyes
      exact Bool.noConfusion ((kc cyes).symm.trans hc)
  · obtain ⟨v, free, hb | hc⟩ := paint_progress (m := m) (b := b) (c := c) openVertices
    · exact ⟨v, free, false_of_no fun same => Bool.noConfusion ((free_yes.mp same).2.1.symm.trans hb)⟩
    · exact ⟨v, free, false_of_no fun same => Bool.noConfusion ((free_yes.mp same).2.2.symm.trans hc)⟩

theorem fewer_untried {n : Nat} {p q : USet n} (new : ∃ v, p v = false ∧ q v = true) :
    countVertices (without (either p q)) < countVertices (without p) := by
  apply count_strict
  · intro v h
    have notMem : either p q v = false := by simpa [without] using h
    simp [without, old_of_union_false notMem]
  · obtain ⟨v, old, added⟩ := new
    exact ⟨v, by simp [without, old], by simp [without, either, added]⟩

theorem fewer_untried_seed {n : Nat} {p : USet n} (active : someVertex (without p) = true) :
    countVertices (without (either p (least (without p)))) < countVertices (without p) := by
  obtain ⟨v, hv⟩ := least_exists active
  have old : p v = false := by simpa [without] using (least_yes.mp hv).1
  exact fewer_untried ⟨v, old, hv⟩

theorem new_seed_nonempty {n : Nat} {m : Nat} {base p : USet n} (next : someVertex (least (without p)) = true) :
    someVertex (repairStart m base (least (without p))) = true := by
  obtain ⟨v, hv⟩ := someVertex_true.mp next
  exact someVertex_true.mpr ⟨v, either_yes.mpr (Or.inr hv)⟩

theorem seeded_shrinks {n : Nat} {m : Nat} {base p : USet n} (next : someVertex (least (without p)) = true) :
    countVertices (unpainted (repairStart m base (least (without p))) empty empty) <
      countVertices (unpainted (empty (n := n)) empty empty) := by
  apply count_strict
  · intro v _
    rfl
  · obtain ⟨v, hv⟩ := someVertex_true.mp (new_seed_nonempty (m := m) (base := base) next)
    exact ⟨v, rfl, by simp [unpainted, without, either, hv]⟩

end EqualBench.VertexRound
