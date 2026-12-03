import OrderPortfolio

namespace EqualBench.OrderPortfolio

open PEqualNP.UniformTemplate

private def triangle (j : Nat) : Nat := j * (j-1) / 2

private theorem triangle_succ (j : Nat) : triangle (j+1) = triangle j + j := by
  cases j with
  | zero => rfl
  | succ j =>
    change (j+2)*(j+1)/2 = (j+1)*j/2+(j+1)
    rw [Nat.mul_comm (j+2) (j+1), Nat.mul_add]
    omega

private theorem triangle_mono {i j : Nat} (h : i ≤ j) : triangle i ≤ triangle j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [triangle_succ]; omega

private theorem pairIdx_eq {i j : Nat} (h : i < j) : pairIdx i j = triangle j + i := by
  simp [pairIdx, triangle, Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]

private theorem pairIdx_unique {i j a b : Nat} (hij : i < j) (hab : a < b)
    (h : pairIdx i j = pairIdx a b) : i = a ∧ j = b := by
  rw [pairIdx_eq hij, pairIdx_eq hab] at h
  have hjb : ¬ j < b := by
    intro hl
    have hm := triangle_mono (Nat.succ_le_of_lt hl)
    rw [triangle_succ] at hm
    omega
  have hbj : ¬ b < j := by
    intro hl
    have hm := triangle_mono (Nat.succ_le_of_lt hl)
    rw [triangle_succ] at hm
    omega
  have he : j = b := by omega
  subst b
  exact ⟨by omega, rfl⟩

private theorem symmetric (m i j : Nat) : adj m i j = adj m j i := by
  have hp : pairIdx i j = pairIdx j i := by simp [pairIdx, Nat.min_comm, Nat.max_comm]
  unfold adj
  rw [hp, bne_comm (a := i) (b := j)]

private def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun j => (List.range j).map (fun i => (i,j)))

private theorem mem_pairs {n : Nat} {p : Nat × Nat} : p ∈ pairs n ↔ p.1 < p.2 ∧ p.2 < n := by
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨j, hj, hp⟩
    rcases List.mem_map.mp hp with ⟨i, hi, e⟩
    subst p
    exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
  · rintro ⟨hi,hj⟩
    exact List.mem_flatMap.mpr ⟨p.2, List.mem_range.mpr hj,
      List.mem_map.mpr ⟨p.1, List.mem_range.mpr hi, rfl⟩⟩

def reverseMask (n m : Nat) : Nat :=
  (pairs n).foldl (fun acc p =>
    if adj m (reverseLabel n p.1) (reverseLabel n p.2) then acc ||| (1 <<< pairIdx p.1 p.2) else acc) 0

private theorem fold_testBit {α : Type} (xs : List α) (keep : α → Bool) (pos : α → Nat) (acc k : Nat) :
    (xs.foldl (fun v x => if keep x then v ||| (1 <<< pos x) else v) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ x, x ∈ xs ∧ keep x = true ∧ pos x = k := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    have hsplit : (∃ y, y ∈ x :: xs ∧ keep y = true ∧ pos y = k) ↔
        (keep x = true ∧ pos x = k) ∨ (∃ y, y ∈ xs ∧ keep y = true ∧ pos y = k) := by
      constructor
      · rintro ⟨y,hy,hkeep,hpos⟩
        rcases List.mem_cons.mp hy with eg | tail
        · subst y; exact Or.inl ⟨hkeep,hpos⟩
        · exact Or.inr ⟨y,tail,hkeep,hpos⟩
      · rintro (⟨ht,hp⟩ | ⟨y,hy,ht,hp⟩)
        · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), ht, hp⟩
        · exact ⟨y, List.mem_cons.mpr (Or.inr hy), ht, hp⟩
    rw [hsplit]
    by_cases h : keep x = true
    · simp only [h, ite_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq, Bool.or_eq_true, true_and, or_assoc]
    · simp [h]

private theorem reverseMask_bit {n m i j : Nat} (hi : i < j) (hj : j < n) :
    (reverseMask n m).testBit (pairIdx i j) = adj m (reverseLabel n i) (reverseLabel n j) := by
  have spec : (reverseMask n m).testBit (pairIdx i j) = true ↔
      adj m (reverseLabel n i) (reverseLabel n j) = true := by
    unfold reverseMask
    rw [fold_testBit]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨⟨a,b⟩, hmem, ha, hp⟩
      obtain ⟨he1,he2⟩ := pairIdx_unique (mem_pairs.mp hmem).1 hi hp
      change a = i at he1
      change b = j at he2
      subst a; subst b
      exact ha
    · intro h
      exact ⟨(i,j), mem_pairs.mpr ⟨hi,hj⟩, h, rfl⟩
  apply Bool.eq_iff_iff.mpr
  exact spec

private theorem reverseMask_adj_ordered {n m i j : Nat} (hi : i < j) (hj : j < n) :
    adj (reverseMask n m) i j = adj m (reverseLabel n i) (reverseLabel n j) := by
  change ((i != j) && (reverseMask n m).testBit (pairIdx i j)) = _
  rw [show (i != j) = true from bne_iff_ne.mpr (Nat.ne_of_lt hi), Bool.true_and]
  exact reverseMask_bit hi hj

theorem reverseMask_adj (n m : Nat) (i j : Nat) (hi : i < n) (hj : j < n) :
    adj (reverseMask n m) i j = adj m (reverseLabel n i) (reverseLabel n j) := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact reverseMask_adj_ordered lt hj
  · subst j; simp [adj]
  · rw [symmetric (reverseMask n m) i j, symmetric m (reverseLabel n i) (reverseLabel n j)]
    exact reverseMask_adj_ordered gt hi

def acceptsEither (n r m : Nat) (T : List Rule) : Bool :=
  answer n r m T || answer n r (reverseMask n m) T

theorem acceptsEither_sound (n r m : Nat) (T : List Rule)
    (sound : ∀ p, answer n r p T = true → threeCol n p = true)
    (accepts : acceptsEither n r m T = true) : threeCol n m = true :=
  twoOrders_sound T r n m (reverseMask n m) (reverseMask_adj n m) sound accepts

end EqualBench.OrderPortfolio
