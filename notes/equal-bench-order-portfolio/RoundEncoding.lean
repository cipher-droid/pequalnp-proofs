import PEqualNP.Defs
import Mathlib.Data.List.FinRange

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate

abbrev Rel (n : Nat) := Fin n → Fin n → Bool
abbrev USet (n : Nat) := Fin n → Bool

def index {n : Nat} (x y : Fin n) : Nat := x.val + n * y.val

def const {n : Nat} (b : Bool) : Rel n := fun _ _ => b

def row {n : Nat} (s : USet n) : Rel n := fun x _ => s x

def col {n : Nat} (s : USet n) : Rel n := fun _ y => s y

def someVertex {n : Nat} (s : USet n) : Bool := (List.finRange n).any s

theorem someVertex_true {n : Nat} {s : USet n} : someVertex s = true ↔ ∃ x, s x = true := by
  simp [someVertex, List.any_eq_true]

def cap {n : Nat} (p q : Rel n) : Rel n := fun x y => p x y && q x y

def cup {n : Nat} (p q : Rel n) : Rel n := fun x y => p x y || q x y

def compl {n : Nat} (p : Rel n) : Rel n := fun x y => !p x y

def exX {n : Nat} (p : Rel n) : Rel n := fun _ y => someVertex (fun u => p u y)

def exY {n : Nat} (p : Rel n) : Rel n := fun x _ => someVertex (fun v => p x v)

def diag {n : Nat} : Rel n := fun x y => x == y

def orderRev {n : Nat} : Rel n := fun x y => decide (y.val < x.val)

def edgeRel {n : Nat} (m : Nat) : Rel n := fun x y => adj m x.val y.val

structure Fits {n : Nat} (w : Nat) (r : Rel n) : Prop where
  high : ∀ t, n ^ 2 ≤ t → w.testBit t = false
  cell : ∀ x y, w.testBit (index x y) = r x y

-- Coordinate laws follow the bit layout in the checked L-lib-7508 soundness proof.
private theorem index_lt {n : Nat} (x y : Fin n) : index x y < n ^ 2 := by
  calc
    index x y < n + n * y.val := Nat.add_lt_add_right x.isLt _
    _ = n * (y.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt y.isLt)

private theorem dig_first {n : Nat} (x y : Fin n) : dig n (index x y) 1 = x.val := by
  change (x.val + n * y.val) / 1 % n = x.val
  rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

private theorem dig_second {n : Nat} (x y : Fin n) : dig n (index x y) 2 = y.val := by
  have pos : 0 < n := Nat.zero_lt_of_lt x.isLt
  simp only [dig, index, show 2 - 1 = 1 by decide, Nat.pow_one]
  rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt x.isLt, Nat.zero_add,
    Nat.mod_eq_of_lt y.isLt]

private theorem replace_x {n : Nat} (x y z : Fin n) : setDig n (index x y) 1 z.val = index z y := by
  unfold setDig
  rw [dig_first]
  change x.val + n * y.val - x.val * 1 + z.val * 1 = z.val + n * y.val
  rw [Nat.mul_one, Nat.mul_one]
  omega

private theorem replace_y {n : Nat} (x y z : Fin n) : setDig n (index x y) 2 z.val = index x z := by
  unfold setDig
  rw [dig_second]
  simp only [index, show 2 - 1 = 1 by decide, Nat.pow_one]
  rw [Nat.mul_comm y.val n, Nat.mul_comm z.val n]
  omega

private theorem foldMask_testBit (p : Nat → Bool) (l : List Nat) (acc t : Nat) :
    (l.foldl (fun a i => if p i then a ||| (1 <<< i) else a) acc).testBit t =
      (acc.testBit t || l.any fun i => decide (i = t) && p i) := by
  induction l generalizing acc with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, ih, List.any_cons]
    by_cases hi : p i = true
    · simp [hi, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
    · simp [hi]

private theorem mask_testBit (n : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf n p).testBit t = (decide (t < n) && p t) := by
  rw [maskOf, foldMask_testBit]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem mask_fits (n : Nat) (p : Nat → Bool) :
    Fits (maskOf (n ^ 2) p) (fun x y : Fin n => p (index x y)) := by
  refine ⟨?_, ?_⟩
  · intro t h
    simp only [mask_testBit, decide_eq_false (Nat.not_lt_of_ge h), Bool.false_and]
  · intro x y
    simp only [mask_testBit, decide_eq_true (index_lt x y), Bool.true_and]

theorem fits_zero (n : Nat) : Fits (n := n) 0 (const false) :=
  ⟨fun _ _ => Nat.zero_testBit _, fun _ _ => Nat.zero_testBit _⟩

theorem fits_and {n a b : Nat} {p q : Rel n} (hp : Fits a p) (hq : Fits b q) : Fits (a &&& b) (cap p q) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    simp [Nat.testBit_and, hp.high t ht]
  · intro x y
    simp only [Nat.testBit_and, hp.cell, hq.cell, cap]

theorem fits_or {n a b : Nat} {p q : Rel n} (hp : Fits a p) (hq : Fits b q) : Fits (a ||| b) (cup p q) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    simp [Nat.testBit_or, hp.high t ht, hq.high t ht]
  · intro x y
    simp only [Nat.testBit_or, hp.cell, hq.cell, cup]

theorem fits_not {n w : Nat} {p : Rel n} (hp : Fits w p) : Fits ((2 ^ (n ^ 2) - 1) ^^^ w) (compl p) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.not_lt_of_ge ht, hp.high t ht]
  · intro x y
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, index_lt x y, hp.cell, compl]

theorem fits_edge (n m : Nat) : Fits (maskOf (n ^ 2) fun t => adj m (dig n t 1) (dig n t 2))
    (edgeRel (n := n) m) := by
  convert mask_fits n (fun t => adj m (dig n t 1) (dig n t 2)) using 1
  funext x y
  simp only [edgeRel, dig_first, dig_second]

theorem fits_diag (n : Nat) : Fits (maskOf (n ^ 2) fun t => dig n t 1 == dig n t 2) (diag (n := n)) := by
  convert mask_fits n (fun t => dig n t 1 == dig n t 2) using 1
  funext x y
  simp only [dig_first, dig_second]
  apply Bool.eq_iff_iff.mpr
  simp [diag, Fin.ext_iff]

theorem fits_order (n : Nat) : Fits (maskOf (n ^ 2) fun t => decide (dig n t 2 < dig n t 1)) (orderRev (n := n)) := by
  convert mask_fits n (fun t => decide (dig n t 2 < dig n t 1)) using 1
  funext x y
  simp only [orderRev, dig_first, dig_second]

def quantified (n a w : Nat) : Nat :=
  maskOf (n ^ 2) fun t => (List.range n).any fun v => w.testBit (setDig n t a v)

theorem fits_exX {n w : Nat} {p : Rel n} (hp : Fits w p) : Fits (quantified n 1 w) (exX p) := by
  have h := mask_fits n (fun t => (List.range n).any fun v => w.testBit (setDig n t 1 v))
  refine ⟨h.high, ?_⟩
  intro x y
  rw [quantified, h.cell, exX]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, someVertex_true]
  constructor
  · rintro ⟨i, hi, hi'⟩
    let z : Fin n := ⟨i, List.mem_range.mp hi⟩
    refine ⟨z, ?_⟩
    rw [← hp.cell z y, ← replace_x x y z]
    exact hi'
  · rintro ⟨z, hz⟩
    refine ⟨z.val, List.mem_range.mpr z.isLt, ?_⟩
    rw [replace_x x y z, hp.cell z y]
    exact hz

theorem fits_exY {n w : Nat} {p : Rel n} (hp : Fits w p) : Fits (quantified n 2 w) (exY p) := by
  have h := mask_fits n (fun t => (List.range n).any fun v => w.testBit (setDig n t 2 v))
  refine ⟨h.high, ?_⟩
  intro x y
  rw [quantified, h.cell, exY]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, someVertex_true]
  constructor
  · rintro ⟨i, hi, hi'⟩
    let z : Fin n := ⟨i, List.mem_range.mp hi⟩
    refine ⟨z, ?_⟩
    rw [← hp.cell x z, ← replace_y x y z]
    exact hi'
  · rintro ⟨z, hz⟩
    refine ⟨z.val, List.mem_range.mpr z.isLt, ?_⟩
    rw [replace_y x y z, hp.cell x z]
    exact hz

theorem exX_row {n : Nat} (s : USet n) : exX (row s) = const (someVertex s) := rfl

theorem exY_col {n : Nat} (s : USet n) : exY (col s) = const (someVertex s) := rfl

theorem exX_diagonal {n : Nat} (s : USet n) : exX (cap diag (row s)) = col s := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  change someVertex (fun u => (u == y) && s u) = true ↔ s y = true
  rw [someVertex_true]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨u, eq, h⟩ => eq ▸ h, fun h => ⟨y, rfl, h⟩⟩

theorem flag_answer {n w : Nat} (pos : 0 < n) {ok : Bool} (h : Fits (n := n) w (const ok)) :
    (w == 2 ^ (n ^ 2) - 1) = ok := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  constructor
  · intro equal
    let z : Fin n := ⟨0, pos⟩
    have atZero := h.cell z z
    rw [equal, Nat.testBit_two_pow_sub_one, decide_eq_true (index_lt z z)] at atZero
    exact atZero.symm
  · intro yes
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases small : t < n ^ 2
    · have divBound : t / n < n := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [Nat.pow_two] using small)
      let x : Fin n := ⟨t % n, Nat.mod_lt _ pos⟩
      let y : Fin n := ⟨t / n, divBound⟩
      have equal : index x y = t := Nat.mod_add_div t n
      rw [← equal, h.cell, Nat.testBit_two_pow_sub_one, decide_eq_true (index_lt x y)]
      exact yes
    · rw [h.high t (Nat.le_of_not_lt small), Nat.testBit_two_pow_sub_one, decide_eq_false small]

end EqualBench.VertexRound
