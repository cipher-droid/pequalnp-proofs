import OrderPortfolio

namespace EqualBench.OrderPortfolio

open PEqualNP.UniformTemplate

private def triangle (j : Nat) : Nat := j * (j - 1) / 2

private theorem triangle_succ (j : Nat) : triangle (j + 1) = triangle j + j := by
  cases j with
  | zero => rfl
  | succ j =>
    change (j + 2) * (j + 1) / 2 = (j + 1) * j / 2 + (j + 1)
    rw [Nat.mul_comm (j + 2) (j + 1), Nat.mul_add]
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

private def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun j => (List.range j).map (fun i => (i, j)))

private theorem mem_pairs {n : Nat} {p : Nat × Nat} : p ∈ pairs n ↔ p.1 < p.2 ∧ p.2 < n := by
  constructor
  · intro h
    rcases List.mem_flatMap.mp h with ⟨j, hj, hp⟩
    rcases List.mem_map.mp hp with ⟨i, hi, e⟩
    subst p
    exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
  · rintro ⟨hi, hj⟩
    exact List.mem_flatMap.mpr ⟨p.2, List.mem_range.mpr hj,
      List.mem_map.mpr ⟨p.1, List.mem_range.mpr hi, rfl⟩⟩

private theorem fold_testBit {α : Type} (xs : List α) (keep : α → Bool) (pos : α → Nat)
    (acc k : Nat) :
    (xs.foldl (fun v x => if keep x then v ||| (1 <<< pos x) else v) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ x, x ∈ xs ∧ keep x = true ∧ pos x = k := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    have hsplit : (∃ y, y ∈ x :: xs ∧ keep y = true ∧ pos y = k) ↔
        (keep x = true ∧ pos x = k) ∨ (∃ y, y ∈ xs ∧ keep y = true ∧ pos y = k) := by
      constructor
      · rintro ⟨y, hy, hkeep, hpos⟩
        rcases List.mem_cons.mp hy with eg | tail
        · subst y; exact Or.inl ⟨hkeep, hpos⟩
        · exact Or.inr ⟨y, tail, hkeep, hpos⟩
      · rintro (⟨ht, hp⟩ | ⟨y, hy, ht, hp⟩)
        · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), ht, hp⟩
        · exact ⟨y, List.mem_cons.mpr (Or.inr hy), ht, hp⟩
    rw [hsplit]
    by_cases h : keep x = true
    · simp only [h, ite_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq, Bool.or_eq_true, true_and, or_assoc]
    · simp [h]

/-- Edge pairs kept when compiling the family mask: the six K4 edges, and one leaf at vertex 0. -/
private def keeps (p : Nat × Nat) : Bool :=
  decide (p.2 < 4) || (decide (p.1 = 0) && decide (4 ≤ p.2))

private theorem keeps_eq (p : Nat × Nat) :
    keeps p = true ↔ p.2 < 4 ∨ (p.1 = 0 ∧ 4 ≤ p.2) := by
  simp [keeps, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- Pair mask of `K₄` on vertices 0..3 with every vertex `v ≥ 4` a leaf at vertex 0. -/
def pendantMask (n : Nat) : Nat :=
  (pairs n).foldl (fun acc p => if keeps p then acc ||| (1 <<< pairIdx p.1 p.2) else acc) 0

/-- On an ordered pair `i < j` the mask bit is set exactly for a K4 edge or a leaf at 0. -/
theorem pendantMask_bit {n i j : Nat} (hi : i < j) (hj : j < n) :
    (pendantMask n).testBit (pairIdx i j) = true ↔ j < 4 ∨ (i = 0 ∧ 4 ≤ j) := by
  unfold pendantMask
  rw [fold_testBit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, hkeep, hpos⟩
    obtain ⟨hab, _⟩ := mem_pairs.mp hmem
    obtain ⟨he1, he2⟩ := pairIdx_unique hab hi hpos
    have hx : (a, b) = (i, j) := Prod.ext he1 he2
    rw [hx] at hkeep
    exact (keeps_eq (i, j)).mp hkeep
  · intro h
    exact ⟨(i, j), mem_pairs.mpr ⟨hi, hj⟩, (keeps_eq (i, j)).mpr h, rfl⟩

private theorem adj_swap (m i j : Nat) : adj m i j = adj m j i := by
  unfold adj
  rw [show pairIdx i j = pairIdx j i by simp [pairIdx, Nat.min_comm, Nat.max_comm],
    bne_comm (a := i) (b := j)]

private theorem adj_small {n i j : Nat} (hi : i < j) (hj : j < n) :
    adj (pendantMask n) i j = true ↔ j < 4 ∨ (i = 0 ∧ 4 ≤ j) := by
  unfold adj
  rw [show (i != j) = true from bne_iff_ne.mpr (Nat.ne_of_lt hi), Bool.true_and]
  exact pendantMask_bit hi hj

/-- Full adjacency of the family mask, for every pair of vertices below the size bound. -/
theorem pendant_adj {n i j : Nat} (hi : i < n) (hj : j < n) :
    adj (pendantMask n) i j = true ↔
      i ≠ j ∧ ((i < 4 ∧ j < 4) ∨ (i = 0 ∧ 4 ≤ j) ∨ (j = 0 ∧ 4 ≤ i)) := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have h := adj_small lt hj
    constructor
    · intro a
      refine ⟨Nat.ne_of_lt lt, ?_⟩
      rcases h.mp a with hj4 | ⟨i0, j4⟩
      · exact Or.inl ⟨by omega, hj4⟩
      · exact Or.inr (Or.inl ⟨i0, j4⟩)
    · rintro ⟨_, hj4 | ⟨i0, j4⟩ | ⟨j0, _⟩⟩
      · exact h.mpr (Or.inl hj4.2)
      · exact h.mpr (Or.inr ⟨i0, j4⟩)
      · omega
  · subst j
    simp [adj]
  · have h := adj_small gt hi
    rw [adj_swap (pendantMask n) i j]
    constructor
    · intro a
      refine ⟨Nat.ne_of_gt gt, ?_⟩
      rcases h.mp a with hi4 | ⟨j0, i4⟩
      · exact Or.inl ⟨hi4, by omega⟩
      · exact Or.inr (Or.inr ⟨j0, i4⟩)
    · rintro ⟨_, hi4 | ⟨i0, j4⟩ | ⟨j0, i4⟩⟩
      · exact h.mpr (Or.inl hi4.1)
      · omega
      · exact h.mpr (Or.inr ⟨j0, i4⟩)

/-- Every leaf `v ≥ 4` is adjacent to vertex 0 alone. -/
theorem pendant_leaf {n v : Nat} (hv : v < n) (h4 : 4 ≤ v) (j : Nat) (hj : j < n) :
    adj (pendantMask n) v j = true ↔ j = 0 := by
  rw [pendant_adj hv hj]
  constructor
  · rintro ⟨_, h | h | h⟩
    · omega
    · omega
    · exact h.1
  · intro h0
    subst h0
    exact ⟨by omega, Or.inr (Or.inr ⟨rfl, h4⟩)⟩

end EqualBench.OrderPortfolio
