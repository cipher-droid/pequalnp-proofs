import PEqualNP.Defs.UniformTemplate
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Lemma

namespace PEqualNP.Outside.L_lib_16319

open PEqualNP.UniformTemplate

def candidate : List Rule := [.prev 120, .prev 79, .prev 83, .prev 86, .prev 93, .prev 96, .prev 99, .eq 1 2, .lt 2 1, .E 1 2, .not 1, .not 2, .ex 1 5, .or 5 6, .or 14 7, .not 15, .ex 1 16, .not 17, .and 8 5, .ex 1 19, .and 10 20, .ex 2 21, .or 5 22, .not 23, .ex 1 24, .and 11 18, .and 11 17, .or 12 13, .and 27 28, .and 29 25, .not 25, .and 29 31, .not 4, .and 8 33, .ex 1 34, .and 9 35, .ex 2 36, .not 37, .and 33 38, .ex 1 39, .and 27 2, .not 13, .and 42 40, .and 41 43, .and 8 39, .ex 1 45, .and 10 46, .ex 2 47, .not 48, .and 3 49, .or 50 39, .and 8 24, .ex 1 52, .and 9 53, .ex 2 54, .not 55, .and 24 56, .and 8 6, .ex 1 58, .and 10 59, .ex 2 60, .and 16 61, .and 8 7, .ex 1 63, .and 10 64, .ex 2 65, .and 16 66, .or 62 67, .ex 1 68, .not 69, .and 8 16, .ex 1 71, .and 9 72, .ex 2 73, .not 74, .and 16 75, .and 70 76, .or 67 77, .or 2 26, .and 26 12, .and 26 2, .and 80 5, .or 3 82, .and 81 39, .or 82 84, .or 4 85, .or 1 32, .or 87 30, .and 88 5, .and 30 57, .and 44 51, .or 90 91, .or 89 92, .and 87 6, .and 32 78, .or 94 95, .and 87 7, .and 32 62, .or 97 98, .or 93 96, .or 100 99, .not 101, .ex 1 102, .not 103, .and 8 93, .ex 1 105, .and 93 106, .and 8 96, .ex 1 108, .and 96 109, .or 107 110, .and 8 99, .ex 1 112, .and 99 113, .or 111 114, .and 10 115, .ex 1 116, .ex 2 117, .not 118, .and 104 119]

private theorem getRel_snoc_lt (cur : List Nat) (v i : Nat) (hi : 1 ≤ i) (hle : i ≤ cur.length) :
    getRel (cur ++ [v]) i = getRel cur i := by
  unfold getRel
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i - 1 < cur.length)]

private theorem getRel_snoc_eq (cur : List Nat) (v : Nat) :
    getRel (cur ++ [v]) (cur.length + 1) = v := by
  unfold getRel
  simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem getRel_foldl_ge (f : List Nat → Rule → Nat) (rs : List Rule) (cur : List Nat)
    (i : Nat) (hi : 1 ≤ i) (hle : i ≤ cur.length) :
    getRel (rs.foldl (fun c rl => c ++ [f c rl]) cur) i = getRel cur i := by
  induction rs generalizing cur with
  | nil => rfl
  | cons rl rest ih =>
    simp only [List.foldl_cons]
    rw [ih (cur ++ [f cur rl]) (by simp; omega), getRel_snoc_lt cur _ i hi hle]

private theorem getRel_foldl_at (f : List Nat → Rule → Nat) (rs : List Rule) (cur : List Nat)
    (k : Nat) (rl : Rule) (hget : rs[k]? = some rl)
    (hloc : ∀ c₁ c₂, (∀ j, 1 ≤ j → j ≤ cur.length + k → getRel c₁ j = getRel c₂ j) → f c₁ rl = f c₂ rl) :
    getRel (rs.foldl (fun c r => c ++ [f c r]) cur) (cur.length + k + 1) =
      f (rs.foldl (fun c r => c ++ [f c r]) cur) rl := by
  induction rs generalizing cur k with
  | nil => simp at hget
  | cons r0 rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.foldl_cons, Nat.add_zero]
      rw [getRel_foldl_ge f rest (cur ++ [f cur r0]) (cur.length + 1) (by omega) (by simp),
        getRel_snoc_eq]
      apply hloc
      intro j hj hle
      rw [getRel_foldl_ge f rest (cur ++ [f cur r0]) j hj (by simp; omega),
        getRel_snoc_lt cur _ j hj hle]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.foldl_cons]
      have hlen : (cur ++ [f cur r0]).length + k' = cur.length + (k' + 1) := by simp; omega
      rw [← hlen]
      exact ih (cur ++ [f cur r0]) k' hget
        (fun c₁ c₂ h => hloc c₁ c₂ (fun j hj hle => h j hj (by omega)))

theorem getRel_round_at (n r m : Nat) (rs : List Rule) (prv : List Nat)
    (i : Nat) (rl : Rule) (hi : 1 ≤ i) (hget : rs[i - 1]? = some rl)
    (hloc : ∀ c₁ c₂, (∀ j, 1 ≤ j → j ≤ i - 1 → getRel c₁ j = getRel c₂ j) →
      evalRule n r m prv c₁ rl = evalRule n r m prv c₂ rl) :
    getRel (PEqualNP.UniformTemplate.round n r m rs prv) i =
      evalRule n r m prv (PEqualNP.UniformTemplate.round n r m rs prv) rl := by
  have h := getRel_foldl_at (evalRule n r m prv) rs [] (i - 1) rl hget (by simpa using hloc)
  have hi' : ([] : List Nat).length + (i - 1) + 1 = i := by simp; omega
  rw [hi'] at h
  exact h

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

abbrev Fits {n : Nat} (w : Nat) (r : Rel n) : Prop :=
    (∀ t, n ^ 2 ≤ t → w.testBit t = false) ∧
    (∀ x y, w.testBit (index x y) = r x y)

theorem Fits.high {n w : Nat} {r : Rel n} (p : Fits w r) : ∀ t, n ^ 2 ≤ t → w.testBit t = false := p.1

theorem Fits.cell {n w : Nat} {r : Rel n} (p : Fits w r) : ∀ x y, w.testBit (index x y) = r x y := p.2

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

abbrev State (n : Nat) : Type :=
    (Bool) ×
    (USet n) ×
    (USet n) ×
    (USet n) ×
    (USet n) ×
    (USet n) ×
    (Bool)

abbrev State.triedBase {n : Nat} (p : State n) : Bool := p.1

abbrev State.base {n : Nat} (p : State n) : USet n := p.2.1

abbrev State.tried {n : Nat} (p : State n) : USet n := p.2.2.1

abbrev State.first {n : Nat} (p : State n) : USet n := p.2.2.2.1

abbrev State.second {n : Nat} (p : State n) : USet n := p.2.2.2.2.1

abbrev State.third {n : Nat} (p : State n) : USet n := p.2.2.2.2.2.1

abbrev State.accepted {n : Nat} (p : State n) : Bool := p.2.2.2.2.2.2

def empty {n : Nat} : USet n := fun _ => false

def start (n : Nat) : State n := ⟨false, empty, empty, empty, empty, empty, false⟩

def both {n : Nat} (a b : USet n) : USet n := fun x => a x && b x

def either {n : Nat} (a b : USet n) : USet n := fun x => a x || b x

def without {n : Nat} (a : USet n) : USet n := fun x => !a x

def gate {n : Nat} (yes : Bool) (a : USet n) : USet n := fun x => yes && a x

def neighbors {n : Nat} (m : Nat) (a : USet n) : USet n :=
  fun x => someVertex (fun y => adj m x.val y.val && a y)

def hasSmaller {n : Nat} (a : USet n) : USet n :=
  fun x => someVertex (fun y => decide (y.val < x.val) && a y)

def least {n : Nat} (a : USet n) : USet n := both a (without (hasSmaller a))

def unpainted {n : Nat} (a b c : USet n) : USet n := without (either (either a b) c)

def available {n : Nat} (m : Nat) (a : USet n) : USet n := without (either a (neighbors m a))

def properCover {n : Nat} (m : Nat) (a b c : USet n) : Bool :=
  !someVertex (unpainted a b c) &&
    !someVertex (fun y => someVertex (fun x => adj m x.val y.val &&
      (((a x && a y) || (b x && b y)) || (c x && c y))))

-- The five sets are unary: base, tried seeds, and the current three color classes.
-- The template updates them in a single graph-level round.
def step {n : Nat} (m : Nat) (s : State n) : State n :=
  let a := s.first
  let b := s.second
  let c := s.third
  let u := unpainted a b c
  let space := available m a
  let seed := least (without s.tried)
  let failed := !s.accepted && !someVertex u
  let running := (!s.accepted && someVertex u) && (!s.triedBase || someVertex a)
  let grow := running && someVertex space
  let paint := running && !someVertex space
  let reseed := ((!s.accepted && someVertex u) && s.triedBase) &&
    (!someVertex a && someVertex seed)
  let toC := both u (neighbors m b)
  let toB := both u (neighbors m c)
  let fresh := gate (!someVertex (either toC toB)) (least u)
  let saveBase := gate (failed && !s.triedBase) a
  let nextA := either (gate ((s.accepted || paint) || grow) a)
    (either (gate grow (least space))
      (gate reseed (either (both s.base (without (neighbors m seed))) seed)))
  let nextB := either (gate (s.accepted || paint) b) (gate paint (either toB fresh))
  let nextC := either (gate (s.accepted || paint) c) (gate paint toC)
  ⟨s.triedBase || failed,
    either s.base saveBase,
    either s.tried (either saveBase (gate (failed && s.triedBase) seed)),
    nextA, nextB, nextC, properCover m nextA nextB nextC⟩

def steps {n : Nat} (m : Nat) : Nat → State n → State n
  | 0, s => s
  | k + 1, s => steps m k (step m s)

abbrev Matches {n : Nat} (raw : List Nat) (s : State n) : Prop :=
    (Fits (getRel raw 79) (const (n := n) s.triedBase)) ∧
    (Fits (getRel raw 83) (row s.base)) ∧
    (Fits (getRel raw 86) (row s.tried)) ∧
    (Fits (getRel raw 93) (row s.first)) ∧
    (Fits (getRel raw 96) (row s.second)) ∧
    (Fits (getRel raw 99) (row s.third)) ∧
    (Fits (getRel raw 120) (const (n := n) s.accepted))

theorem Matches.triedBase {n : Nat} {raw : List Nat} {s : State n} (p : Matches raw s) : Fits (getRel raw 79) (const (n := n) s.triedBase) := p.1

theorem Matches.base {n : Nat} {raw : List Nat} {s : State n} (p : Matches raw s) : Fits (getRel raw 83) (row s.base) := p.2.1

theorem Matches.tried {n : Nat} {raw : List Nat} {s : State n} (p : Matches raw s) : Fits (getRel raw 86) (row s.tried) := p.2.2.1

theorem Matches.first {n : Nat} {raw : List Nat} {s : State n} (p : Matches raw s) : Fits (getRel raw 93) (row s.first) := p.2.2.2.1

theorem Matches.second {n : Nat} {raw : List Nat} {s : State n} (p : Matches raw s) : Fits (getRel raw 96) (row s.second) := p.2.2.2.2.1

theorem Matches.third {n : Nat} {raw : List Nat} {s : State n} (p : Matches raw s) : Fits (getRel raw 99) (row s.third) := p.2.2.2.2.2.1

theorem Matches.accepted {n : Nat} {raw : List Nat} {s : State n} (p : Matches raw s) : Fits (getRel raw 120) (const (n := n) s.accepted) := p.2.2.2.2.2.2

theorem visited_neighbor {n : Nat} (m : Nat) (a : USet n) :
    exY (cap (edgeRel m) (col a)) = row (neighbors m a) := rfl

theorem earlier_vertex {n : Nat} (a : USet n) :
    exY (cap orderRev (col a)) = row (hasSmaller a) := rfl

private abbrev stepAt (n m : Nat) (raw : List Nat) (i : Nat) : Nat :=
  getRel (PEqualNP.UniformTemplate.round n 2 m candidate raw) i

private abbrev ruleAt (i : Nat) (r : Rule) : Prop := candidate[i - 1]? = some r

private theorem binaryAt {n m i j k : Nat} {raw : List Nat}
    (code : ruleAt i (.and j k)) (range : 1 ≤ i ∧ 1 ≤ j ∧ j < i ∧ 1 ≤ k ∧ k < i)
    {a b : Rel n} (left : Fits (stepAt n m raw j) a) (right : Fits (stepAt n m raw k) b) :
    Fits (stepAt n m raw i) (cap a b) := by
  unfold stepAt
  rw [getRel_round_at n 2 m candidate raw i (.and j k) range.1 code]
  · exact fits_and left right
  · intro c d agrees
    simp only [evalRule, agrees j range.2.1 (by omega), agrees k range.2.2.2.1 (by omega)]

private theorem eitherAt {n m i j k : Nat} {raw : List Nat}
    (code : ruleAt i (.or j k)) (range : 1 ≤ i ∧ 1 ≤ j ∧ j < i ∧ 1 ≤ k ∧ k < i)
    {a b : Rel n} (left : Fits (stepAt n m raw j) a) (right : Fits (stepAt n m raw k) b) :
    Fits (stepAt n m raw i) (cup a b) := by
  unfold stepAt
  rw [getRel_round_at n 2 m candidate raw i (.or j k) range.1 code]
  · exact fits_or left right
  · intro c d agrees
    simp only [evalRule, agrees j range.2.1 (by omega), agrees k range.2.2.2.1 (by omega)]

private theorem notAt {n m i j : Nat} {raw : List Nat}
    (code : ruleAt i (.not j)) (range : 1 ≤ i ∧ 1 ≤ j ∧ j < i)
    {a : Rel n} (arg : Fits (stepAt n m raw j) a) : Fits (stepAt n m raw i) (compl a) := by
  unfold stepAt
  rw [getRel_round_at n 2 m candidate raw i (.not j) range.1 code]
  · exact fits_not arg
  · intro c d agrees
    simp only [evalRule, agrees j range.2.1 (by omega)]

private theorem exXAt {n m i j : Nat} {raw : List Nat}
    (code : ruleAt i (.ex 1 j)) (range : 1 ≤ i ∧ 1 ≤ j ∧ j < i)
    {a : Rel n} (arg : Fits (stepAt n m raw j) a) : Fits (stepAt n m raw i) (exX a) := by
  unfold stepAt
  rw [getRel_round_at n 2 m candidate raw i (.ex 1 j) range.1 code]
  · exact fits_exX arg
  · intro c d agrees
    simp only [evalRule, agrees j range.2.1 (by omega)]

private theorem exYAt {n m i j : Nat} {raw : List Nat}
    (code : ruleAt i (.ex 2 j)) (range : 1 ≤ i ∧ 1 ≤ j ∧ j < i)
    {a : Rel n} (arg : Fits (stepAt n m raw j) a) : Fits (stepAt n m raw i) (exY a) := by
  unfold stepAt
  rw [getRel_round_at n 2 m candidate raw i (.ex 2 j) range.1 code]
  · exact fits_exY arg
  · intro c d agrees
    simp only [evalRule, agrees j range.2.1 (by omega)]

private theorem prevAt {n m i j : Nat} {raw : List Nat} {a : Rel n}
    (code : ruleAt i (.prev j)) (range : 1 ≤ i) (arg : Fits (getRel raw j) a) : Fits (stepAt n m raw i) a := by
  unfold stepAt
  rw [getRel_round_at n 2 m candidate raw i (.prev j) range code (by intros; rfl)]
  exact arg

private theorem diagAt {n m i : Nat} {raw : List Nat}
    (code : ruleAt i (.eq 1 2)) (range : 1 ≤ i) : Fits (stepAt n m raw i) (diag (n := n)) := by
  unfold stepAt
  rw [getRel_round_at n 2 m candidate raw i (.eq 1 2) range code (by intros; rfl)]
  exact fits_diag n

private theorem orderAt {n m i : Nat} {raw : List Nat}
    (code : ruleAt i (.lt 2 1)) (range : 1 ≤ i) : Fits (stepAt n m raw i) (orderRev (n := n)) := by
  unfold stepAt
  rw [getRel_round_at n 2 m candidate raw i (.lt 2 1) range code (by intros; rfl)]
  exact fits_order n

private theorem edgeAt {n m i : Nat} {raw : List Nat}
    (code : ruleAt i (.E 1 2)) (range : 1 ≤ i) : Fits (stepAt n m raw i) (edgeRel (n := n) m) := by
  unfold stepAt
  rw [getRel_round_at n 2 m candidate raw i (.E 1 2) range code (by intros; rfl)]
  exact fits_edge n m

private theorem castFit {n w : Nat} {p q : Rel n} (h : Fits w p) (eq : p = q) : Fits w q :=
  eq ▸ h

-- For arbitrary bitsets satisfying the seven live-register invariants, the next
-- literal round encodes exactly the next state of the graph-level machine.
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
theorem round_matches {n m : Nat} {raw : List Nat} {s : State n} (h : Matches raw s) :
    Matches (PEqualNP.UniformTemplate.round n 2 m candidate raw) (step m s) := by
  let q1 : Bool := s.accepted
  have h1 : Fits (stepAt n m raw 1) (const (n := n) q1) :=
    prevAt (i := 1) (by rfl) (by decide) h.accepted
  let q2 : Bool := s.triedBase
  have h2 : Fits (stepAt n m raw 2) (const (n := n) q2) :=
    prevAt (i := 2) (by rfl) (by decide) h.triedBase
  let q3 : USet n := s.base
  have h3 : Fits (stepAt n m raw 3) (row q3) :=
    prevAt (i := 3) (by rfl) (by decide) h.base
  let q4 : USet n := s.tried
  have h4 : Fits (stepAt n m raw 4) (row q4) :=
    prevAt (i := 4) (by rfl) (by decide) h.tried
  let q5 : USet n := s.first
  have h5 : Fits (stepAt n m raw 5) (row q5) :=
    prevAt (i := 5) (by rfl) (by decide) h.first
  let q6 : USet n := s.second
  have h6 : Fits (stepAt n m raw 6) (row q6) :=
    prevAt (i := 6) (by rfl) (by decide) h.second
  let q7 : USet n := s.third
  have h7 : Fits (stepAt n m raw 7) (row q7) :=
    prevAt (i := 7) (by rfl) (by decide) h.third
  let q8 : Rel n := diag
  have h8 : Fits (stepAt n m raw 8) q8 :=
    diagAt (i := 8) (by rfl) (by decide)
  let q9 : Rel n := orderRev
  have h9 : Fits (stepAt n m raw 9) q9 :=
    orderAt (i := 9) (by rfl) (by decide)
  let q10 : Rel n := edgeRel m
  have h10 : Fits (stepAt n m raw 10) q10 :=
    edgeAt (i := 10) (by rfl) (by decide)
  let q11 : Bool := !q1
  have h11 : Fits (stepAt n m raw 11) (const (n := n) q11) :=
    notAt (i := 11) (by rfl) (by decide) h1
  let q12 : Bool := !q2
  have h12 : Fits (stepAt n m raw 12) (const (n := n) q12) :=
    notAt (i := 12) (by rfl) (by decide) h2
  let q13 : Bool := someVertex q5
  have h13 : Fits (stepAt n m raw 13) (const (n := n) q13) :=
    exXAt (i := 13) (by rfl) (by decide) h5
  let q14 : USet n := either q5 q6
  have h14 : Fits (stepAt n m raw 14) (row q14) :=
    eitherAt (i := 14) (by rfl) (by decide) h5 h6
  let q15 : USet n := either q14 q7
  have h15 : Fits (stepAt n m raw 15) (row q15) :=
    eitherAt (i := 15) (by rfl) (by decide) h14 h7
  let q16 : USet n := without q15
  have h16 : Fits (stepAt n m raw 16) (row q16) :=
    notAt (i := 16) (by rfl) (by decide) h15
  let q17 : Bool := someVertex q16
  have h17 : Fits (stepAt n m raw 17) (const (n := n) q17) :=
    exXAt (i := 17) (by rfl) (by decide) h16
  let q18 : Bool := !q17
  have h18 : Fits (stepAt n m raw 18) (const (n := n) q18) :=
    notAt (i := 18) (by rfl) (by decide) h17
  let q19 : Rel n := cap q8 (row q5)
  have h19 : Fits (stepAt n m raw 19) q19 :=
    binaryAt (i := 19) (by rfl) (by decide) h8 h5
  let q20 : USet n := q5
  have h20 : Fits (stepAt n m raw 20) (col q20) :=
    castFit (exXAt (i := 20) (by rfl) (by decide) h19) (exX_diagonal q5)
  let q21 : Rel n := cap q10 (col q20)
  have h21 : Fits (stepAt n m raw 21) q21 :=
    binaryAt (i := 21) (by rfl) (by decide) h10 h20
  let q22 : USet n := neighbors m q5
  have h22 : Fits (stepAt n m raw 22) (row q22) :=
    castFit (exYAt (i := 22) (by rfl) (by decide) h21) (visited_neighbor m q5)
  let q23 : USet n := either q5 q22
  have h23 : Fits (stepAt n m raw 23) (row q23) :=
    eitherAt (i := 23) (by rfl) (by decide) h5 h22
  let q24 : USet n := without q23
  have h24 : Fits (stepAt n m raw 24) (row q24) :=
    notAt (i := 24) (by rfl) (by decide) h23
  let q25 : Bool := someVertex q24
  have h25 : Fits (stepAt n m raw 25) (const (n := n) q25) :=
    exXAt (i := 25) (by rfl) (by decide) h24
  let q26 : Bool := q11 && q18
  have h26 : Fits (stepAt n m raw 26) (const (n := n) q26) :=
    binaryAt (i := 26) (by rfl) (by decide) h11 h18
  let q27 : Bool := q11 && q17
  have h27 : Fits (stepAt n m raw 27) (const (n := n) q27) :=
    binaryAt (i := 27) (by rfl) (by decide) h11 h17
  let q28 : Bool := q12 || q13
  have h28 : Fits (stepAt n m raw 28) (const (n := n) q28) :=
    eitherAt (i := 28) (by rfl) (by decide) h12 h13
  let q29 : Bool := q27 && q28
  have h29 : Fits (stepAt n m raw 29) (const (n := n) q29) :=
    binaryAt (i := 29) (by rfl) (by decide) h27 h28
  let q30 : Bool := q29 && q25
  have h30 : Fits (stepAt n m raw 30) (const (n := n) q30) :=
    binaryAt (i := 30) (by rfl) (by decide) h29 h25
  let q31 : Bool := !q25
  have h31 : Fits (stepAt n m raw 31) (const (n := n) q31) :=
    notAt (i := 31) (by rfl) (by decide) h25
  let q32 : Bool := q29 && q31
  have h32 : Fits (stepAt n m raw 32) (const (n := n) q32) :=
    binaryAt (i := 32) (by rfl) (by decide) h29 h31
  let q33 : USet n := without q4
  have h33 : Fits (stepAt n m raw 33) (row q33) :=
    notAt (i := 33) (by rfl) (by decide) h4
  let q34 : Rel n := cap q8 (row q33)
  have h34 : Fits (stepAt n m raw 34) q34 :=
    binaryAt (i := 34) (by rfl) (by decide) h8 h33
  let q35 : USet n := q33
  have h35 : Fits (stepAt n m raw 35) (col q35) :=
    castFit (exXAt (i := 35) (by rfl) (by decide) h34) (exX_diagonal q33)
  let q36 : Rel n := cap q9 (col q35)
  have h36 : Fits (stepAt n m raw 36) q36 :=
    binaryAt (i := 36) (by rfl) (by decide) h9 h35
  let q37 : USet n := hasSmaller q33
  have h37 : Fits (stepAt n m raw 37) (row q37) :=
    castFit (exYAt (i := 37) (by rfl) (by decide) h36) (earlier_vertex q33)
  let q38 : USet n := without q37
  have h38 : Fits (stepAt n m raw 38) (row q38) :=
    notAt (i := 38) (by rfl) (by decide) h37
  let q39 : USet n := both q33 q38
  have h39 : Fits (stepAt n m raw 39) (row q39) :=
    binaryAt (i := 39) (by rfl) (by decide) h33 h38
  let q40 : Bool := someVertex q39
  have h40 : Fits (stepAt n m raw 40) (const (n := n) q40) :=
    exXAt (i := 40) (by rfl) (by decide) h39
  let q41 : Bool := q27 && q2
  have h41 : Fits (stepAt n m raw 41) (const (n := n) q41) :=
    binaryAt (i := 41) (by rfl) (by decide) h27 h2
  let q42 : Bool := !q13
  have h42 : Fits (stepAt n m raw 42) (const (n := n) q42) :=
    notAt (i := 42) (by rfl) (by decide) h13
  let q43 : Bool := q42 && q40
  have h43 : Fits (stepAt n m raw 43) (const (n := n) q43) :=
    binaryAt (i := 43) (by rfl) (by decide) h42 h40
  let q44 : Bool := q41 && q43
  have h44 : Fits (stepAt n m raw 44) (const (n := n) q44) :=
    binaryAt (i := 44) (by rfl) (by decide) h41 h43
  let q45 : Rel n := cap q8 (row q39)
  have h45 : Fits (stepAt n m raw 45) q45 :=
    binaryAt (i := 45) (by rfl) (by decide) h8 h39
  let q46 : USet n := q39
  have h46 : Fits (stepAt n m raw 46) (col q46) :=
    castFit (exXAt (i := 46) (by rfl) (by decide) h45) (exX_diagonal q39)
  let q47 : Rel n := cap q10 (col q46)
  have h47 : Fits (stepAt n m raw 47) q47 :=
    binaryAt (i := 47) (by rfl) (by decide) h10 h46
  let q48 : USet n := neighbors m q39
  have h48 : Fits (stepAt n m raw 48) (row q48) :=
    castFit (exYAt (i := 48) (by rfl) (by decide) h47) (visited_neighbor m q39)
  let q49 : USet n := without q48
  have h49 : Fits (stepAt n m raw 49) (row q49) :=
    notAt (i := 49) (by rfl) (by decide) h48
  let q50 : USet n := both q3 q49
  have h50 : Fits (stepAt n m raw 50) (row q50) :=
    binaryAt (i := 50) (by rfl) (by decide) h3 h49
  let q51 : USet n := either q50 q39
  have h51 : Fits (stepAt n m raw 51) (row q51) :=
    eitherAt (i := 51) (by rfl) (by decide) h50 h39
  let q52 : Rel n := cap q8 (row q24)
  have h52 : Fits (stepAt n m raw 52) q52 :=
    binaryAt (i := 52) (by rfl) (by decide) h8 h24
  let q53 : USet n := q24
  have h53 : Fits (stepAt n m raw 53) (col q53) :=
    castFit (exXAt (i := 53) (by rfl) (by decide) h52) (exX_diagonal q24)
  let q54 : Rel n := cap q9 (col q53)
  have h54 : Fits (stepAt n m raw 54) q54 :=
    binaryAt (i := 54) (by rfl) (by decide) h9 h53
  let q55 : USet n := hasSmaller q24
  have h55 : Fits (stepAt n m raw 55) (row q55) :=
    castFit (exYAt (i := 55) (by rfl) (by decide) h54) (earlier_vertex q24)
  let q56 : USet n := without q55
  have h56 : Fits (stepAt n m raw 56) (row q56) :=
    notAt (i := 56) (by rfl) (by decide) h55
  let q57 : USet n := both q24 q56
  have h57 : Fits (stepAt n m raw 57) (row q57) :=
    binaryAt (i := 57) (by rfl) (by decide) h24 h56
  let q58 : Rel n := cap q8 (row q6)
  have h58 : Fits (stepAt n m raw 58) q58 :=
    binaryAt (i := 58) (by rfl) (by decide) h8 h6
  let q59 : USet n := q6
  have h59 : Fits (stepAt n m raw 59) (col q59) :=
    castFit (exXAt (i := 59) (by rfl) (by decide) h58) (exX_diagonal q6)
  let q60 : Rel n := cap q10 (col q59)
  have h60 : Fits (stepAt n m raw 60) q60 :=
    binaryAt (i := 60) (by rfl) (by decide) h10 h59
  let q61 : USet n := neighbors m q6
  have h61 : Fits (stepAt n m raw 61) (row q61) :=
    castFit (exYAt (i := 61) (by rfl) (by decide) h60) (visited_neighbor m q6)
  let q62 : USet n := both q16 q61
  have h62 : Fits (stepAt n m raw 62) (row q62) :=
    binaryAt (i := 62) (by rfl) (by decide) h16 h61
  let q63 : Rel n := cap q8 (row q7)
  have h63 : Fits (stepAt n m raw 63) q63 :=
    binaryAt (i := 63) (by rfl) (by decide) h8 h7
  let q64 : USet n := q7
  have h64 : Fits (stepAt n m raw 64) (col q64) :=
    castFit (exXAt (i := 64) (by rfl) (by decide) h63) (exX_diagonal q7)
  let q65 : Rel n := cap q10 (col q64)
  have h65 : Fits (stepAt n m raw 65) q65 :=
    binaryAt (i := 65) (by rfl) (by decide) h10 h64
  let q66 : USet n := neighbors m q7
  have h66 : Fits (stepAt n m raw 66) (row q66) :=
    castFit (exYAt (i := 66) (by rfl) (by decide) h65) (visited_neighbor m q7)
  let q67 : USet n := both q16 q66
  have h67 : Fits (stepAt n m raw 67) (row q67) :=
    binaryAt (i := 67) (by rfl) (by decide) h16 h66
  let q68 : USet n := either q62 q67
  have h68 : Fits (stepAt n m raw 68) (row q68) :=
    eitherAt (i := 68) (by rfl) (by decide) h62 h67
  let q69 : Bool := someVertex q68
  have h69 : Fits (stepAt n m raw 69) (const (n := n) q69) :=
    exXAt (i := 69) (by rfl) (by decide) h68
  let q70 : Bool := !q69
  have h70 : Fits (stepAt n m raw 70) (const (n := n) q70) :=
    notAt (i := 70) (by rfl) (by decide) h69
  let q71 : Rel n := cap q8 (row q16)
  have h71 : Fits (stepAt n m raw 71) q71 :=
    binaryAt (i := 71) (by rfl) (by decide) h8 h16
  let q72 : USet n := q16
  have h72 : Fits (stepAt n m raw 72) (col q72) :=
    castFit (exXAt (i := 72) (by rfl) (by decide) h71) (exX_diagonal q16)
  let q73 : Rel n := cap q9 (col q72)
  have h73 : Fits (stepAt n m raw 73) q73 :=
    binaryAt (i := 73) (by rfl) (by decide) h9 h72
  let q74 : USet n := hasSmaller q16
  have h74 : Fits (stepAt n m raw 74) (row q74) :=
    castFit (exYAt (i := 74) (by rfl) (by decide) h73) (earlier_vertex q16)
  let q75 : USet n := without q74
  have h75 : Fits (stepAt n m raw 75) (row q75) :=
    notAt (i := 75) (by rfl) (by decide) h74
  let q76 : USet n := both q16 q75
  have h76 : Fits (stepAt n m raw 76) (row q76) :=
    binaryAt (i := 76) (by rfl) (by decide) h16 h75
  let q77 : USet n := gate q70 q76
  have h77 : Fits (stepAt n m raw 77) (row q77) :=
    binaryAt (i := 77) (by rfl) (by decide) h70 h76
  let q78 : USet n := either q67 q77
  have h78 : Fits (stepAt n m raw 78) (row q78) :=
    eitherAt (i := 78) (by rfl) (by decide) h67 h77
  let q79 : Bool := q2 || q26
  have h79 : Fits (stepAt n m raw 79) (const (n := n) q79) :=
    eitherAt (i := 79) (by rfl) (by decide) h2 h26
  let q80 : Bool := q26 && q12
  have h80 : Fits (stepAt n m raw 80) (const (n := n) q80) :=
    binaryAt (i := 80) (by rfl) (by decide) h26 h12
  let q81 : Bool := q26 && q2
  have h81 : Fits (stepAt n m raw 81) (const (n := n) q81) :=
    binaryAt (i := 81) (by rfl) (by decide) h26 h2
  let q82 : USet n := gate q80 q5
  have h82 : Fits (stepAt n m raw 82) (row q82) :=
    binaryAt (i := 82) (by rfl) (by decide) h80 h5
  let q83 : USet n := either q3 q82
  have h83 : Fits (stepAt n m raw 83) (row q83) :=
    eitherAt (i := 83) (by rfl) (by decide) h3 h82
  let q84 : USet n := gate q81 q39
  have h84 : Fits (stepAt n m raw 84) (row q84) :=
    binaryAt (i := 84) (by rfl) (by decide) h81 h39
  let q85 : USet n := either q82 q84
  have h85 : Fits (stepAt n m raw 85) (row q85) :=
    eitherAt (i := 85) (by rfl) (by decide) h82 h84
  let q86 : USet n := either q4 q85
  have h86 : Fits (stepAt n m raw 86) (row q86) :=
    eitherAt (i := 86) (by rfl) (by decide) h4 h85
  let q87 : Bool := q1 || q32
  have h87 : Fits (stepAt n m raw 87) (const (n := n) q87) :=
    eitherAt (i := 87) (by rfl) (by decide) h1 h32
  let q88 : Bool := q87 || q30
  have h88 : Fits (stepAt n m raw 88) (const (n := n) q88) :=
    eitherAt (i := 88) (by rfl) (by decide) h87 h30
  let q89 : USet n := gate q88 q5
  have h89 : Fits (stepAt n m raw 89) (row q89) :=
    binaryAt (i := 89) (by rfl) (by decide) h88 h5
  let q90 : USet n := gate q30 q57
  have h90 : Fits (stepAt n m raw 90) (row q90) :=
    binaryAt (i := 90) (by rfl) (by decide) h30 h57
  let q91 : USet n := gate q44 q51
  have h91 : Fits (stepAt n m raw 91) (row q91) :=
    binaryAt (i := 91) (by rfl) (by decide) h44 h51
  let q92 : USet n := either q90 q91
  have h92 : Fits (stepAt n m raw 92) (row q92) :=
    eitherAt (i := 92) (by rfl) (by decide) h90 h91
  let q93 : USet n := either q89 q92
  have h93 : Fits (stepAt n m raw 93) (row q93) :=
    eitherAt (i := 93) (by rfl) (by decide) h89 h92
  let q94 : USet n := gate q87 q6
  have h94 : Fits (stepAt n m raw 94) (row q94) :=
    binaryAt (i := 94) (by rfl) (by decide) h87 h6
  let q95 : USet n := gate q32 q78
  have h95 : Fits (stepAt n m raw 95) (row q95) :=
    binaryAt (i := 95) (by rfl) (by decide) h32 h78
  let q96 : USet n := either q94 q95
  have h96 : Fits (stepAt n m raw 96) (row q96) :=
    eitherAt (i := 96) (by rfl) (by decide) h94 h95
  let q97 : USet n := gate q87 q7
  have h97 : Fits (stepAt n m raw 97) (row q97) :=
    binaryAt (i := 97) (by rfl) (by decide) h87 h7
  let q98 : USet n := gate q32 q62
  have h98 : Fits (stepAt n m raw 98) (row q98) :=
    binaryAt (i := 98) (by rfl) (by decide) h32 h62
  let q99 : USet n := either q97 q98
  have h99 : Fits (stepAt n m raw 99) (row q99) :=
    eitherAt (i := 99) (by rfl) (by decide) h97 h98
  let q100 : USet n := either q93 q96
  have h100 : Fits (stepAt n m raw 100) (row q100) :=
    eitherAt (i := 100) (by rfl) (by decide) h93 h96
  let q101 : USet n := either q100 q99
  have h101 : Fits (stepAt n m raw 101) (row q101) :=
    eitherAt (i := 101) (by rfl) (by decide) h100 h99
  let q102 : USet n := without q101
  have h102 : Fits (stepAt n m raw 102) (row q102) :=
    notAt (i := 102) (by rfl) (by decide) h101
  let q103 : Bool := someVertex q102
  have h103 : Fits (stepAt n m raw 103) (const (n := n) q103) :=
    exXAt (i := 103) (by rfl) (by decide) h102
  let q104 : Bool := !q103
  have h104 : Fits (stepAt n m raw 104) (const (n := n) q104) :=
    notAt (i := 104) (by rfl) (by decide) h103
  let q105 : Rel n := cap q8 (row q93)
  have h105 : Fits (stepAt n m raw 105) q105 :=
    binaryAt (i := 105) (by rfl) (by decide) h8 h93
  let q106 : USet n := q93
  have h106 : Fits (stepAt n m raw 106) (col q106) :=
    castFit (exXAt (i := 106) (by rfl) (by decide) h105) (exX_diagonal q93)
  let q107 : Rel n := cap (row q93) (col q106)
  have h107 : Fits (stepAt n m raw 107) q107 :=
    binaryAt (i := 107) (by rfl) (by decide) h93 h106
  let q108 : Rel n := cap q8 (row q96)
  have h108 : Fits (stepAt n m raw 108) q108 :=
    binaryAt (i := 108) (by rfl) (by decide) h8 h96
  let q109 : USet n := q96
  have h109 : Fits (stepAt n m raw 109) (col q109) :=
    castFit (exXAt (i := 109) (by rfl) (by decide) h108) (exX_diagonal q96)
  let q110 : Rel n := cap (row q96) (col q109)
  have h110 : Fits (stepAt n m raw 110) q110 :=
    binaryAt (i := 110) (by rfl) (by decide) h96 h109
  let q111 : Rel n := cup q107 q110
  have h111 : Fits (stepAt n m raw 111) q111 :=
    eitherAt (i := 111) (by rfl) (by decide) h107 h110
  let q112 : Rel n := cap q8 (row q99)
  have h112 : Fits (stepAt n m raw 112) q112 :=
    binaryAt (i := 112) (by rfl) (by decide) h8 h99
  let q113 : USet n := q99
  have h113 : Fits (stepAt n m raw 113) (col q113) :=
    castFit (exXAt (i := 113) (by rfl) (by decide) h112) (exX_diagonal q99)
  let q114 : Rel n := cap (row q99) (col q113)
  have h114 : Fits (stepAt n m raw 114) q114 :=
    binaryAt (i := 114) (by rfl) (by decide) h99 h113
  let q115 : Rel n := cup q111 q114
  have h115 : Fits (stepAt n m raw 115) q115 :=
    eitherAt (i := 115) (by rfl) (by decide) h111 h114
  let q116 : Rel n := cap q10 q115
  have h116 : Fits (stepAt n m raw 116) q116 :=
    binaryAt (i := 116) (by rfl) (by decide) h10 h115
  let q117 : USet n := fun y => someVertex (fun x => q116 x y)
  have h117 : Fits (stepAt n m raw 117) (col q117) :=
    exXAt (i := 117) (by rfl) (by decide) h116
  let q118 : Bool := someVertex q117
  have h118 : Fits (stepAt n m raw 118) (const (n := n) q118) :=
    exYAt (i := 118) (by rfl) (by decide) h117
  let q119 : Bool := !q118
  have h119 : Fits (stepAt n m raw 119) (const (n := n) q119) :=
    notAt (i := 119) (by rfl) (by decide) h118
  let q120 : Bool := q104 && q119
  have h120 : Fits (stepAt n m raw 120) (const (n := n) q120) :=
    binaryAt (i := 120) (by rfl) (by decide) h104 h119
  exact ⟨h79, h83, h86, h93, h96, h99, h120⟩

theorem start_matches (n : Nat) : Matches (candidate.map fun _ => 0) (start n) := by
  exact ⟨fits_zero n, fits_zero n, fits_zero n, fits_zero n, fits_zero n, fits_zero n, fits_zero n⟩

theorem iter_matches {n m : Nat} (clock : Nat) {raw : List Nat} {s : State n} (h : Matches raw s) :
    Matches (iter n 2 m candidate clock raw) (steps m clock s) := by
  induction clock generalizing raw s with
  | zero => exact h
  | succ k ih => exact ih (round_matches h)

def clockAnswer (n m clock : Nat) : Bool :=
  getRel (iter n 2 m candidate clock (candidate.map fun _ => 0)) candidate.length == 2 ^ (n ^ 2) - 1

theorem clockAnswer_eq_vertex {n : Nat} (m clock : Nat) (nonempty : 0 < n) :
    clockAnswer n m clock = (steps m clock (start n)).accepted :=
  flag_answer nonempty (iter_matches clock (start_matches n)).accepted

-- This is a uniform equivalence at the actual acceptance clock, not a census.
theorem answer_eq_vertex {n : Nat} (m : Nat) (nonempty : 0 < n) :
    answer n 2 m candidate = (steps m (candidate.length * n ^ 2) (start n)).accepted :=
  clockAnswer_eq_vertex m _ nonempty

@[local simp] private theorem no_gate {n : Nat} (a : USet n) : gate false a = empty := rfl

@[local simp] private theorem yes_gate {n : Nat} (a : USet n) : gate true a = a := rfl

@[local simp] private theorem empty_left {n : Nat} (a : USet n) : either empty a = a := rfl

@[local simp] private theorem empty_right {n : Nat} (a : USet n) : either a empty = a := by
  funext x
  simp [either, empty]

def repairStart {n : Nat} (m : Nat) (base seed : USet n) : USet n :=
  either (both base (without (neighbors m seed))) seed

def paintNext {n : Nat} (m : Nat) (u b c : USet n) : USet n × USet n :=
  let toC := both u (neighbors m b)
  let toB := both u (neighbors m c)
  let fresh := if someVertex (either toC toB) then empty else least u
  (either b (either toB fresh), either c toC)

-- An alternative form using mutually exclusive control-flow branches.
def branchStep {n : Nat} (m : Nat) (s : State n) : State n :=
  let a := s.first
  let b := s.second
  let c := s.third
  let u := unpainted a b c
  let space := available m a
  let seed := least (without s.tried)
  let failed := !s.accepted && !someVertex u
  let sets : USet n × USet n × USet n :=
    if s.accepted then (a,b,c)
    else if someVertex u then
      if !s.triedBase || someVertex a then
        if someVertex space then (either a (least space), empty, empty)
        else (a, paintNext m u b c)
      else if someVertex seed then (repairStart m s.base seed, empty, empty)
      else (empty,empty,empty)
    else (empty,empty,empty)
  let base := if failed && !s.triedBase then either s.base a else s.base
  let tried := if failed then if s.triedBase then either s.tried seed else either s.tried a else s.tried
  ⟨s.triedBase || failed, base, tried, sets.1, sets.2.1, sets.2.2,
    properCover m sets.1 sets.2.1 sets.2.2⟩

-- The fields below are only used to select branches, so Boolean case analysis is finite.
set_option maxHeartbeats 950000 in
theorem step_eq_branch {n : Nat} (m : Nat) (s : State n) : step m s = branchStep m s := by
  have fresh (b : Bool) (p : USet n) : gate (!b) p = (if b then empty else p) := by
    cases b <;> simp
  unfold step branchStep
  dsimp only
  rw [fresh]
  cases s.accepted
  · cases someVertex (unpainted s.first s.second s.third)
    · cases s.triedBase <;> simp
    · cases s.triedBase
      · cases someVertex (available m s.first) <;> simp [paintNext]
      · cases someVertex s.first
        · cases someVertex (least (without s.tried)) <;> simp [repairStart]
        · cases someVertex (available m s.first) <;> simp [paintNext]
  · simp

def branchSteps {n : Nat} (m : Nat) : Nat → State n → State n
  | 0, s => s
  | k + 1, s => branchSteps m k (branchStep m s)

theorem steps_eq_branch {n : Nat} (m k : Nat) (s : State n) : steps m k s = branchSteps m k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [steps, branchSteps, step_eq_branch, ih]

theorem clockAnswer_eq_branch {n : Nat} (m clock : Nat) (nonempty : 0 < n) :
    clockAnswer n m clock = (branchSteps m clock (start n)).accepted := by
  rw [clockAnswer_eq_vertex m clock nonempty, steps_eq_branch]

theorem answer_eq_branch {n : Nat} (m : Nat) (nonempty : 0 < n) :
    answer n 2 m candidate = (branchSteps m (candidate.length * n ^ 2) (start n)).accepted := by
  rw [answer_eq_vertex m nonempty, steps_eq_branch]

theorem flag_consistent {n : Nat} (m : Nat) (s : State n) :
    (branchStep m s).accepted = properCover m (branchStep m s).first (branchStep m s).second
      (branchStep m s).third := rfl

theorem accepted_stays {n : Nat} {m : Nat} {s : State n} (ok : s.accepted = true)
    (consistent : properCover m s.first s.second s.third = s.accepted) : branchStep m s = s := by
  rcases s with ⟨triedBase, base, tried, a, b, c, accepted⟩
  change accepted = true at ok
  change properCover m a b c = accepted at consistent
  simp [branchStep, ok, consistent]

theorem branchSteps_add {n : Nat} (m a b : Nat) (s : State n) :
    branchSteps m (a+b) s = branchSteps m b (branchSteps m a s) := by
  induction a generalizing s with
  | zero => simp [branchSteps]
  | succ a ih =>
    rw [Nat.succ_add, branchSteps, branchSteps, ih]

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

abbrev Reachable {n : Nat} (m : Nat) (s : State n) : Prop :=
    (properCover m s.first s.second s.third = s.accepted) ∧
    (someVertex (available m s.first) = true → s.second = empty ∧ s.third = empty) ∧
    (s.triedBase = false → s.tried = empty) ∧
    (s.triedBase = true → someVertex s.first = true → someVertex (without s.tried) = true)

theorem Reachable.honest {n m : Nat} {s : State n} (p : Reachable m s) : properCover m s.first s.second s.third = s.accepted := p.1

theorem Reachable.beforePaint {n m : Nat} {s : State n} (p : Reachable m s) : someVertex (available m s.first) = true → s.second = empty ∧ s.third = empty := p.2.1

theorem Reachable.beforeSeeds {n m : Nat} {s : State n} (p : Reachable m s) : s.triedBase = false → s.tried = empty := p.2.2.1

theorem Reachable.activeSeed {n m : Nat} {s : State n} (p : Reachable m s) : s.triedBase = true → someVertex s.first = true → someVertex (without s.tried) = true := p.2.2.2

private theorem start_ok {n m : Nat} (pos : 0 < n) : Reachable m (start n) := by
  exact ⟨proper_empty m pos, fun _ => ⟨rfl,rfl⟩, fun _ => rfl,
    fun impossible _ => Bool.noConfusion impossible⟩

private def pending {n : Nat} (s : State n) : Nat := countVertices (unpainted s.first s.second s.third)

private def seedsLeft {n : Nat} (s : State n) : Nat := countVertices (without s.tried)

private def rawRank {n : Nat} (s : State n) : Nat := (n+1) * seedsLeft s + pending s

private def rank {n : Nat} (s : State n) : Nat := rawRank s - n

private theorem empty_classes {n m : Nat} {s : State n} (pos : 0 < n) (good : Reachable m s)
    (first : s.first = empty) : s.second = empty ∧ s.third = empty := by
  apply good.beforePaint
  rw [first, available_empty]
  exact has_full pos

private theorem covered_has_first {n m : Nat} {s : State n} (pos : 0 < n) (h : Reachable m s)
    (covered : someVertex (unpainted s.first s.second s.third) = false) : someVertex s.first = true := by
  apply true_of_not_false
  intro noFirst
  have a := empty_of_none noFirst
  obtain ⟨b,c⟩ := empty_classes pos h a
  rw [a,b,c] at covered
  exact Bool.noConfusion ((has_full pos).symm.trans covered)

private theorem floor {n m : Nat} {s : State n} (pos : 0 < n) (h : Reachable m s) : n ≤ rawRank s := by
  by_cases has : someVertex (without s.tried) = true
  · have hi : n+1 ≤ (n+1) * seedsLeft s := by
      simpa [seedsLeft] using Nat.mul_le_mul_left (n+1) (count_pos has)
    unfold rawRank
    omega
  · have g : s.triedBase = true := by
      apply true_of_not_false
      intro no
      apply has
      rw [h.beforeSeeds no]
      exact has_full pos
    have a := empty_of_none (false_of_no (fun yes => has (h.activeSeed g yes)))
    obtain ⟨b,c⟩ := empty_classes pos h a
    unfold rawRank pending
    rw [a,b,c, show unpainted (empty (n := n)) empty empty = (fun _ => true) from rfl, count_full]
    omega

private theorem rank_from_raw {n m : Nat} {s v : State n} (pos : 0 < n) (inv : Reachable m v)
    (down : rawRank v < rawRank s) : rank v < rank s := by
  have room := floor pos inv
  unfold rank
  omega

private theorem rank_reset {n : Nat} {s v : State n} (paid : seedsLeft v < seedsLeft s) : rawRank v < rawRank s := by
  have charge := Nat.mul_le_mul_left (n+1) (Nat.succ_le_of_lt paid)
  rw [Nat.mul_succ] at charge
  have cap : pending v ≤ n := count_le _
  unfold rawRank
  omega

private theorem rank_work {n : Nat} {s v : State n} (same : seedsLeft v = seedsLeft s)
    (mark : pending v < pending s) : rawRank v < rawRank s := by
  unfold rawRank
  rw [same]
  exact Nat.add_lt_add_left mark _

private def failedSeeds {n : Nat} (s : State n) : USet n :=
  either s.tried (if s.triedBase then least (without s.tried) else s.first)

private def cleared {n : Nat} (s : State n) : State n :=
  ⟨true, if s.triedBase then s.base else either s.base s.first, failedSeeds s, empty,empty,empty,false⟩

private theorem clear_step {n m : Nat} {s : State n} (pos : 0 < n) (nok : s.accepted = false)
    (covered : someVertex (unpainted s.first s.second s.third) = false) :
    branchStep m s = cleared s := by
  cases hg : s.triedBase <;> simp [branchStep, cleared, failedSeeds, nok, covered, hg, proper_empty m pos]

private theorem clear_ok {n m : Nat} {s : State n} (pos : 0 < n) : Reachable m (cleared s) :=
  ⟨proper_empty m pos, fun _ => ⟨rfl,rfl⟩, fun bad => Bool.noConfusion bad,
    fun _ bad => Bool.noConfusion ((empty_none n).symm.trans bad)⟩

private theorem clear_pays {n m : Nat} {s : State n} (inv : Reachable m s)
    (hasFirst : someVertex s.first = true) : seedsLeft (cleared s) < seedsLeft s := by
  change countVertices (without (failedSeeds s)) < countVertices (without s.tried)
  by_cases h : s.triedBase = true
  · simpa only [failedSeeds, ite_eq_left h] using fewer_untried_seed (inv.activeSeed h hasFirst)
  · have hh := false_of_no h
    obtain ⟨v, hv⟩ := someVertex_true.mp hasFirst
    have clean : s.tried v = false := by rw [inv.beforeSeeds hh]; rfl
    simpa only [failedSeeds, ite_eq_right h] using fewer_untried ⟨v, clean, hv⟩

private def shape {n : Nat} (m : Nat) (old : State n) (a b c : USet n) : State n :=
  ⟨old.triedBase, old.base, old.tried, a,b,c,properCover m a b c⟩

private theorem phase_seed {n m : Nat} {s : State n} (h : Reachable m s)
    (running : (!s.triedBase || someVertex s.first) = true) (on : s.triedBase = true) :
    someVertex (without s.tried) = true :=
  h.activeSeed on (by simpa [on] using running)

private theorem rank_grow {n m : Nat} {s : State n} (inv : Reachable m s)
    (canGrow : someVertex (available m s.first) = true) :
    rawRank (shape m s (either s.first (least (available m s.first))) empty empty) < rawRank s := by
  apply rank_work (s := s) (v := shape m s (either s.first (least (available m s.first))) empty empty) rfl
  obtain ⟨b,c⟩ := inv.beforePaint canGrow
  unfold pending
  rw [b,c]
  exact grew_union canGrow

private theorem open_phase {n m : Nat} {s : State n} (pos : 0 < n) (h : Reachable m s)
    (nok : s.accepted = false) (uncovered : someVertex (unpainted s.first s.second s.third) = true) :
    Reachable m (branchStep m s) ∧ (branchStep m s = s ∨ rank (branchStep m s) < rank s) := by
  by_cases running : (!s.triedBase || someVertex s.first) = true
  · by_cases canGrow : someVertex (available m s.first) = true
    · let updated := shape m s (either s.first (least (available m s.first))) empty empty
      have e : branchStep m s = updated := by
        simp [branchStep, updated, shape, nok, uncovered, running, canGrow]
      have inv : Reachable m updated :=
        ⟨rfl, fun _ => ⟨rfl,rfl⟩, h.beforeSeeds, fun on _ => phase_seed (s := s) h running on⟩
      rw [e]
      exact ⟨inv, Or.inr (rank_from_raw pos inv (rank_grow h canGrow))⟩
    · let pair := paintNext m (unpainted s.first s.second s.third) s.second s.third
      let updated := shape m s s.first pair.1 pair.2
      have e : branchStep m s = updated := by
        simp [branchStep, updated, shape, pair, nok, uncovered, running, canGrow]
      have inv : Reachable m updated := ⟨rfl, fun impossible => (canGrow impossible).elim,
        h.beforeSeeds, fun on _ => phase_seed (s := s) h running on⟩
      rw [e]
      have less : rawRank updated < rawRank s := rank_work rfl (painted_some uncovered)
      exact ⟨inv, Or.inr (rank_from_raw pos inv less)⟩
  · have halt := false_of_no running
    have on : s.triedBase = true := by
      apply true_of_not_false
      intro hoff
      simp [hoff] at halt
    have a : s.first = empty := empty_of_none (by simpa [on] using halt)
    obtain ⟨b,c⟩ := empty_classes pos h a
    by_cases seed : someVertex (least (without s.tried)) = true
    · let updated := shape m s (repairStart m s.base (least (without s.tried))) empty empty
      have eq : branchStep m s = updated := by
        simp [branchStep, updated, shape, nok, uncovered, running, seed]
      have nonempty : someVertex (without s.tried) = true := by
        obtain ⟨v, hv⟩ := someVertex_true.mp seed
        exact someVertex_true.mpr ⟨v, (least_yes.mp hv).1⟩
      have inv : Reachable m updated := ⟨rfl, fun _ => ⟨rfl,rfl⟩, h.beforeSeeds, fun _ _ => nonempty⟩
      have less : pending updated < pending s := by
        unfold pending
        change countVertices (unpainted (repairStart m s.base (least (without s.tried))) empty empty) < _
        rw [a,b,c]
        exact seeded_shrinks seed
      rw [eq]
      exact ⟨inv, Or.inr (rank_from_raw pos inv (rank_work rfl less))⟩
    · have fixed : branchStep m s = s := by
        calc
          _ = ⟨s.triedBase, s.base, s.tried, empty,empty,empty,false⟩ := by
            simp [branchStep, nok, uncovered, running, seed, proper_empty m pos]
          _ = ⟨s.triedBase, s.base, s.tried, s.first,s.second,s.third,s.accepted⟩ := by rw [a,b,c,nok]
          _ = s := by cases s; rfl
      rw [fixed]
      exact ⟨h, Or.inl rfl⟩

private theorem progress_or_fixed {n m : Nat} {s : State n} (pos : 0 < n) (inv : Reachable m s) :
    Reachable m (branchStep m s) ∧ (branchStep m s = s ∨ rank (branchStep m s) < rank s) := by
  cases now : s.accepted with
  | true =>
    have fixed := accepted_stays now inv.honest
    rw [fixed]
    exact ⟨inv, Or.inl rfl⟩
  | false =>
    cases covered : someVertex (unpainted s.first s.second s.third) with
    | true => exact open_phase pos inv now covered
    | false =>
      rw [clear_step pos now covered]
      have next : Reachable m (cleared s) := clear_ok pos
      exact ⟨next, Or.inr (rank_from_raw pos next (rank_reset (clear_pays inv (covered_has_first pos inv covered))))⟩

private theorem holds_after {n m : Nat} {s : State n} (fixed : branchStep m s = s) (r : Nat) :
    branchSteps m r s = s := by
  induction r with
  | zero => rfl
  | succ r ih => rw [branchSteps, fixed, ih]

private theorem fixed_in {n m : Nat} (pos : 0 < n) (k : Nat) {s : State n} (inv : Reachable m s)
    (bound : rank s ≤ k) : branchStep m (branchSteps m k s) = branchSteps m k s := by
  induction k generalizing s with
  | zero =>
    change branchStep m s = s
    rcases (progress_or_fixed pos inv).2 with fixed | down
    · exact fixed
    · omega
  | succ k ih =>
    rcases progress_or_fixed pos inv with ⟨next, fixed | down⟩
    · rw [holds_after fixed (k+1)]
      exact fixed
    · exact ih next (by omega)

-- All seven live fields reach a fixed point for every graph, including rejected ones.
theorem branch_convergence {n : Nat} (m k : Nat) (pos : 0 < n) (late : n * (n+1) ≤ k) :
    branchStep m (branchSteps m k (start n)) = branchSteps m k (start n) := by
  apply fixed_in pos k (start_ok pos)
  have r : rank (start n) = n * (n+1) := by
    change (n+1) * countVertices (fun _ : Fin n => true) + countVertices (fun _ : Fin n => true) - n = _
    rw [count_full, Nat.add_sub_cancel, Nat.mul_comm]
  exact r ▸ late

theorem branch_convergence_next {n : Nat} (m k : Nat) (pos : 0 < n) (late : n * (n+1) ≤ k) :
    branchSteps m (k+1) (start n) = branchSteps m k (start n) := by
  rw [branchSteps_add]
  exact branch_convergence m k pos late

theorem clockAnswer_stable {n : Nat} (m : Nat) (pos : 0 < n) {k t : Nat}
    (late : n * (n+1) ≤ k) (more : k ≤ t) : clockAnswer n m t = clockAnswer n m k := by
  rw [clockAnswer_eq_branch m t pos, clockAnswer_eq_branch m k pos]
  rw [show t = k + (t-k) by omega, branchSteps_add, holds_after (branch_convergence m k pos late)]

private def prevIndices (rules : List Rule) : List Nat :=
  rules.filterMap fun r => match r with | .prev i => some i | _ => none

private theorem prev_candidate : prevIndices candidate = [120,79,83,86,93,96,99] := rfl

private theorem fold_prev_eq (n r m : Nat) (rules : List Rule) (a b cur : List Nat)
    (agree : ∀ i ∈ prevIndices rules, getRel a i = getRel b i) :
    rules.foldl (fun s rl => s ++ [evalRule n r m a s rl]) cur =
      rules.foldl (fun s rl => s ++ [evalRule n r m b s rl]) cur := by
  induction rules generalizing cur with
  | nil => rfl
  | cons head tail ih =>
    have same : evalRule n r m a cur head = evalRule n r m b cur head := by
      cases head <;> try rfl
      case prev i => exact agree i (by simp [prevIndices])
    simp only [List.foldl_cons, same]
    apply ih
    intro i hi
    apply agree i
    cases head <;> simp [prevIndices] at hi ⊢ <;> first | exact hi | exact Or.inr hi

private theorem fits_unique {n a b : Nat} (pos : 0 < n) {r : Rel n}
    (ha : Fits a r) (hb : Fits b r) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases small : t < n^2
  · have divBound : t / n < n := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [Nat.pow_two] using small)
    let x : Fin n := ⟨t % n, Nat.mod_lt t pos⟩
    let y : Fin n := ⟨t / n, divBound⟩
    have digit : index x y = t := Nat.mod_add_div t n
    rw [← digit, ha.cell, hb.cell]
  · rw [ha.high t (Nat.le_of_not_lt small), hb.high t (Nat.le_of_not_lt small)]

private theorem round_of_matches {n m : Nat} (pos : 0 < n) {s : State n} {a b : List Nat}
    (ha : Matches a s) (hb : Matches b s) : round n 2 m candidate a = round n 2 m candidate b := by
  exact fold_prev_eq n 2 m candidate a b [] (by
    intro i hi
    rw [prev_candidate] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h | h | h | h | h <;> subst i
    · exact fits_unique pos ha.accepted hb.accepted
    · exact fits_unique pos ha.triedBase hb.triedBase
    · exact fits_unique pos ha.base hb.base
    · exact fits_unique pos ha.tried hb.tried
    · exact fits_unique pos ha.first hb.first
    · exact fits_unique pos ha.second hb.second
    · exact fits_unique pos ha.third hb.third)

private theorem iter_succ_right (n r m : Nat) (rules : List Rule) (k : Nat) (raw : List Nat) :
    iter n r m rules (k + 1) raw = round n r m rules (iter n r m rules k raw) := by
  induction k generalizing raw with
  | zero => rfl
  | succ k ih =>
    change iter n r m rules (k + 1) (round n r m rules raw) =
      round n r m rules (iter n r m rules k (round n r m rules raw))
    exact ih _

-- The original 120 packed relations, starting with the literal all-zero list.
def literalState (n m k : Nat) : List Nat :=
  iter n 2 m candidate k (candidate.map fun _ => 0)

private theorem literal_next (n m k : Nat) :
    literalState n m (k+1) = round n 2 m candidate (literalState n m k) := by
  exact iter_succ_right n 2 m candidate k _

private theorem literal_matches (n m k : Nat) :
    Matches (literalState n m k) (branchSteps m k (start n)) := by
  rw [← steps_eq_branch]
  exact iter_matches k (start_matches n)

-- Every relation in the literal list is stable, not just rule 120.
theorem literal_convergence {n : Nat} (m k : Nat) (pos : 0 < n) (late : n*(n+1)+1 ≤ k) :
    literalState n m (k+1) = literalState n m k := by
  cases k with
  | zero => omega
  | succ t =>
    have before : n*(n+1) ≤ t := by omega
    have h := literal_matches n m (t+1)
    rw [branch_convergence_next m t pos before] at h
    calc
      literalState n m (t+1+1) = round n 2 m candidate (literalState n m (t+1)) := literal_next n m (t+1)
      _ = round n 2 m candidate (literalState n m t) := round_of_matches pos h (literal_matches n m t)
      _ = literalState n m (t+1) := (literal_next n m t).symm

-- At or after the bound, the entire literal list agrees with every later round.
theorem literalState_stable {n : Nat} (m : Nat) (pos : 0 < n) {k t : Nat}
    (late : n*(n+1)+1 ≤ k) (more : k ≤ t) : literalState n m t = literalState n m k := by
  induction t, more using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    rw [literal_convergence m t pos (Nat.le_trans late h), ih]

-- Replacing the official clock by the shorter clock preserves every answer.
theorem answer_at_quadratic_clock {n : Nat} (m : Nat) (pos : 0 < n) :
    answer n 2 m candidate = clockAnswer n m (n*(n+1)) := by
  change clockAnswer n m (candidate.length * n^2) = _
  apply clockAnswer_stable m pos (Nat.le_refl _)
  rw [show candidate.length = 120 by rfl]
  calc
    n * (n+1) ≤ n * (2*n) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * n^2 := by rw [Nat.pow_two]; ac_rfl
    _ ≤ 120 * n^2 := Nat.mul_le_mul_right _ (by decide)

end PEqualNP.Outside.L_lib_16319

open PEqualNP.Outside.L_lib_16319

theorem PEqualNP.Outside.L_lib_16319 :
let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 120, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 86, PEqualNP.UniformTemplate.Rule.prev 93, PEqualNP.UniformTemplate.Rule.prev 96, PEqualNP.UniformTemplate.Rule.prev 99, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.ex 1 5, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.or 14 7, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.not 17, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 10 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.or 5 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 11 17, PEqualNP.UniformTemplate.Rule.or 12 13, PEqualNP.UniformTemplate.Rule.and 27 28, PEqualNP.UniformTemplate.Rule.and 29 25, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 8 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 9 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 33 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 27 2, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.and 42 40, PEqualNP.UniformTemplate.Rule.and 41 43, PEqualNP.UniformTemplate.Rule.and 8 39, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 10 46, PEqualNP.UniformTemplate.Rule.ex 2 47, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 3 49, PEqualNP.UniformTemplate.Rule.or 50 39, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 9 53, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.not 55, PEqualNP.UniformTemplate.Rule.and 24 56, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 10 59, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 16 61, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 63, PEqualNP.UniformTemplate.Rule.and 10 64, PEqualNP.UniformTemplate.Rule.ex 2 65, PEqualNP.UniformTemplate.Rule.and 16 66, PEqualNP.UniformTemplate.Rule.or 62 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.not 69, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 1 71, PEqualNP.UniformTemplate.Rule.and 9 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.not 74, PEqualNP.UniformTemplate.Rule.and 16 75, PEqualNP.UniformTemplate.Rule.and 70 76, PEqualNP.UniformTemplate.Rule.or 67 77, PEqualNP.UniformTemplate.Rule.or 2 26, PEqualNP.UniformTemplate.Rule.and 26 12, PEqualNP.UniformTemplate.Rule.and 26 2, PEqualNP.UniformTemplate.Rule.and 80 5, PEqualNP.UniformTemplate.Rule.or 3 82, PEqualNP.UniformTemplate.Rule.and 81 39, PEqualNP.UniformTemplate.Rule.or 82 84, PEqualNP.UniformTemplate.Rule.or 4 85, PEqualNP.UniformTemplate.Rule.or 1 32, PEqualNP.UniformTemplate.Rule.or 87 30, PEqualNP.UniformTemplate.Rule.and 88 5, PEqualNP.UniformTemplate.Rule.and 30 57, PEqualNP.UniformTemplate.Rule.and 44 51, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.and 87 6, PEqualNP.UniformTemplate.Rule.and 32 78, PEqualNP.UniformTemplate.Rule.or 94 95, PEqualNP.UniformTemplate.Rule.and 87 7, PEqualNP.UniformTemplate.Rule.and 32 62, PEqualNP.UniformTemplate.Rule.or 97 98, PEqualNP.UniformTemplate.Rule.or 93 96, PEqualNP.UniformTemplate.Rule.or 100 99, PEqualNP.UniformTemplate.Rule.not 101, PEqualNP.UniformTemplate.Rule.ex 1 102, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 8 93, PEqualNP.UniformTemplate.Rule.ex 1 105, PEqualNP.UniformTemplate.Rule.and 93 106, PEqualNP.UniformTemplate.Rule.and 8 96, PEqualNP.UniformTemplate.Rule.ex 1 108, PEqualNP.UniformTemplate.Rule.and 96 109, PEqualNP.UniformTemplate.Rule.or 107 110, PEqualNP.UniformTemplate.Rule.and 8 99, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.and 99 113, PEqualNP.UniformTemplate.Rule.or 111 114, PEqualNP.UniformTemplate.Rule.and 10 115, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.ex 2 117, PEqualNP.UniformTemplate.Rule.not 118, PEqualNP.UniformTemplate.Rule.and 104 119];
∀ n m : Nat, 1 ≤ n →
  let cutoff := n * (n + 1)
  let state := fun t : Nat =>
    PEqualNP.UniformTemplate.iter n 2 m T t (T.map fun _ => 0)
  let accepts := fun t : Nat =>
    PEqualNP.UniformTemplate.getRel (state t) T.length == 2 ^ (n ^ 2) - 1
  (∀ t : Nat, cutoff + 1 ≤ t → state t = state (cutoff + 1)) ∧
  (∀ t : Nat, cutoff ≤ t → accepts t = accepts cutoff) ∧
  accepts cutoff = accepts (120 * n ^ 2) ∧
  accepts cutoff = PEqualNP.UniformTemplate.answer n 2 m T := by
  intro T n m hn
  change (∀ t : Nat, n * (n + 1) + 1 ≤ t →
      literalState n m t = literalState n m (n * (n + 1) + 1)) ∧
    (∀ t : Nat, n * (n + 1) ≤ t → clockAnswer n m t = clockAnswer n m (n * (n + 1))) ∧
    clockAnswer n m (n * (n + 1)) = clockAnswer n m (120 * n ^ 2) ∧
    clockAnswer n m (n * (n + 1)) = PEqualNP.UniformTemplate.answer n 2 m candidate
  have pos : 0 < n := hn
  have official := (answer_at_quadratic_clock m pos).symm
  refine ⟨fun t later => literalState_stable m pos (Nat.le_refl _) later,
    fun t later => clockAnswer_stable m pos (Nat.le_refl _) later, ?_, official⟩
  simpa only [PEqualNP.UniformTemplate.answer, clockAnswer, show candidate.length = 120 by rfl]
    using official
