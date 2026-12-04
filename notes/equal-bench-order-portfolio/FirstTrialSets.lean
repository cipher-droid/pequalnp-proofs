import BranchMachine
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate

theorem noVertex {n : Nat} {a : USet n} : someVertex a = false ↔ ∀ v, a v = false := by
  constructor
  · intro none v
    cases h : a v
    · rfl
    · have yes := someVertex_true.mpr ⟨v, h⟩
      rw [none] at yes
      contradiction
  · intro none
    cases h : someVertex a
    · rfl
    · obtain ⟨v, hv⟩ := someVertex_true.mp h
      rw [none v] at hv
      contradiction

theorem either_yes {n : Nat} {p q : USet n} {v : Fin n} :
    either p q v = true ↔ p v = true ∨ q v = true := by simp [either]

theorem both_yes {n : Nat} {p q : USet n} {v : Fin n} :
    both p q v = true ↔ p v = true ∧ q v = true := by simp [both]

theorem empty_eq {n : Nat} (v : Fin n) : empty v = false := rfl

theorem adj_comm (m u v : Nat) : adj m u v = adj m v u := by
  have index_eq : pairIdx u v = pairIdx v u := by simp [pairIdx, Nat.min_comm, Nat.max_comm]
  unfold adj
  rw [index_eq, bne_comm (a := u) (b := v)]

theorem free_yes {n : Nat} {a b c : USet n} {v : Fin n} :
    unpainted a b c v = true ↔ a v = false ∧ b v = false ∧ c v = false := by
  simp [unpainted, without, either, and_assoc]

theorem no_room {n : Nat} {a : USet n} {m : Nat} {v : Fin n} :
    available m a v = true ↔
      a v = false ∧ ∀ u, a u = true → adj m v.val u.val = false := by
  simp [available, without, either, neighbors, noVertex]
  intro _
  constructor
  · intro avoid u hu
    cases e : adj m v.val u.val
    · rfl
    · rw [avoid u e] at hu
      contradiction
  · intro avoid u e
    cases hu : a u
    · rfl
    · rw [avoid u hu] at e
      contradiction

theorem least_yes {n : Nat} {a : USet n} {v : Fin n} :
    least a v = true ↔ a v = true ∧ ∀ u : Fin n, u.val < v.val → a u = false := by
  simp [least, both, hasSmaller, without, noVertex]

theorem least_exists {n : Nat} {a : USet n} (some : someVertex a = true) : ∃ v, least a v = true := by
  classical
  let p (k : Nat) := ∃ v : Fin n, v.val = k ∧ a v = true
  obtain ⟨v, av⟩ := someVertex_true.mp some
  have ex : ∃ k, p k := ⟨v.val, v, rfl, av⟩
  obtain ⟨x, hx, ax⟩ := Nat.find_spec ex
  refine ⟨x, least_yes.mpr ⟨ax, ?_⟩⟩
  intro y before
  cases hy : a y
  · rfl
  · exact (Nat.find_min ex (hx ▸ before) ⟨y, rfl, hy⟩).elim

theorem least_unique {n : Nat} {a : USet n} {x y : Fin n} (hx : least a x = true)
    (hy : least a y = true) : x = y := by
  obtain ⟨ax, dx⟩ := least_yes.mp hx
  obtain ⟨ay, dy⟩ := least_yes.mp hy
  rcases lt_trichotomy x.val y.val with h | h | h
  · rw [dy x h] at ax
    contradiction
  · exact Fin.ext h
  · rw [dx y h] at ay
    contradiction

def Independent {n : Nat} (m : Nat) (a : USet n) : Prop :=
  ∀ u v, a u = true → a v = true → adj m u.val v.val = false

theorem extend_first {n m : Nat} {a : USet n} (h : Independent m a) :
    Independent m (either a (least (available m a))) := by
  intro u v hu hv
  rcases either_yes.mp hu with oldU | newU <;> rcases either_yes.mp hv with oldV | newV
  · exact h u v oldU oldV
  · rw [adj_comm m u.val v.val]
    exact (no_room.mp (least_yes.mp newV).1).2 u oldU
  · exact (no_room.mp (least_yes.mp newU).1).2 v oldV
  · have eq := least_unique newU newV
    simp [eq, adj]

def ProperOnRest {n : Nat} (m : Nat) (a : USet n) (f : USet n) : Prop :=
  ∀ u v, a u = false → a v = false → adj m u.val v.val = true → f u ≠ f v

structure Oriented {n : Nat} (m : Nat) (a b c : USet n) : Prop where
  outsideB : ∀ v, b v = true → a v = false
  outsideC : ∀ v, c v = true → a v = false
  coloring : ∃ f, ProperOnRest m a f ∧
    (∀ v, b v = true → f v = false) ∧ (∀ v, c v = true → f v = true)

theorem oriented_empty {n m : Nat} {a f : USet n} (h : ProperOnRest m a f) : Oriented m a empty empty :=
  ⟨fun _ hb => Bool.noConfusion hb, fun _ hc => Bool.noConfusion hc,
    ⟨f, h, fun _ hb => Bool.noConfusion hb, fun _ hc => Bool.noConfusion hc⟩⟩

private theorem opposite {a b : Bool} (d : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem copy_oriented {n m : Nat} {a b c d : USet n} (h : Oriented m a b c)
    (contains : ∀ v, d v = false → a v = false) : Oriented m d empty empty := by
  obtain ⟨f, good, _, _⟩ := h.coloring
  exact oriented_empty (f := f) (fun u v hu hv e => good u v (contains u hu) (contains v hv) e)

theorem cover_if_done {n m : Nat} {a b c : USet n} (ia : Independent m a)
    (rest : Oriented m a b c) (done : someVertex (unpainted a b c) = false) :
    properCover m a b c = true := by
  obtain ⟨f, proper, bf, cf⟩ := rest.coloring
  have ib : Independent m b := by
    intro u v hu hv
    cases e : adj m u.val v.val
    · rfl
    · exact (proper u v (rest.outsideB u hu) (rest.outsideB v hv) e ((bf u hu).trans (bf v hv).symm)).elim
  have ic : Independent m c := by
    intro u v hu hv
    cases e : adj m u.val v.val
    · rfl
    · exact (proper u v (rest.outsideC u hu) (rest.outsideC v hv) e ((cf u hu).trans (cf v hv).symm)).elim
  unfold properCover
  rw [done]
  simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true']
  apply noVertex.mpr
  intro v
  apply noVertex.mpr
  intro u
  cases e : adj m u.val v.val
  · rfl
  · have noConflict (p : USet n) (ip : Independent m p) : (p u && p v) = false := by
      cases hu : p u <;> cases hv : p v
      all_goals try rfl
      rw [ip u v hu hv] at e
      contradiction
    rw [noConflict a ia, noConflict b ib, noConflict c ic]
    rfl

theorem opposite_false {a b : Bool} (h : a ≠ b) (btrue : b = true) : a = false := by
  rw [opposite h, btrue]
  rfl

theorem opposite_true {a b : Bool} (h : a ≠ b) (bfalse : b = false) : a = true := by
  rw [opposite h, bfalse]
  rfl

end EqualBench.VertexRound
