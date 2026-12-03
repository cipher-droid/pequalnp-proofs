import PEqualNP.Defs.UniformTemplate

namespace EqualBench.OrderPortfolio

open PEqualNP.UniformTemplate

private def encode3 : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + 3 * encode3 n (fun j => f (j + 1))

private theorem encode3_lt (n : Nat) (f : Nat → Nat) (hf : ∀ i, i < n → f i < 3) :
    encode3 n f < 3 ^ n := by
  induction n generalizing f with
  | zero => simp [encode3]
  | succ n ih =>
    have h₀ := hf 0 (by omega)
    have htail := ih (fun j => f (j+1)) (by intro i hi; exact hf (i+1) (by omega))
    simp only [encode3, Nat.pow_succ]
    omega

private theorem encode3_digit (n : Nat) (f : Nat → Nat) (hf : ∀ i, i < n → f i < 3)
    (i : Nat) (hi : i < n) : dig 3 (encode3 n f) (i+1) = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have h₀ := hf 0 (by omega)
    cases i with
    | zero =>
      simp only [dig, encode3, Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      omega
    | succ i =>
      have hd : (f 0 + 3 * encode3 n (fun j => f (j+1))) / 3 = encode3 n (fun j => f (j+1)) := by
        omega
      have htail := ih (fun j => f (j+1)) (by intro j hj; exact hf (j+1) (by omega)) i (by omega)
      simp only [dig, Nat.add_sub_cancel] at htail ⊢
      rw [encode3, Nat.pow_succ', ← Nat.div_div_eq_div_mul, hd]
      exact htail

private theorem as_coloring (n m : Nat) : threeCol n m = true ↔
    ∃ f : Nat → Nat, (∀ i, i < n → f i < 3) ∧
      ∀ u v, u < n → v < n → adj m u v = true → f u ≠ f v := by
  unfold threeCol
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, _, h⟩
    simp only [List.all_eq_true, List.mem_range] at h
    refine ⟨fun i => dig 3 c (i+1), fun _ _ => Nat.mod_lt _ (by decide), ?_⟩
    intro u v hu hv ha he
    have hp := h u hu v hv
    simp [ha, he] at hp
  · rintro ⟨f, hf, h⟩
    refine ⟨encode3 n f, List.mem_range.mpr (encode3_lt n f hf), ?_⟩
    simp only [List.all_eq_true, List.mem_range]
    intro u hu v hv
    rw [encode3_digit n f hf u hu, encode3_digit n f hf v hv]
    cases ha : adj m u v with
    | false => rfl
    | true => simp [h u v hu hv ha]

-- Mapping vertices into a colorable graph carries a proper coloring back.
theorem threeCol_pullback (n k m m' : Nat) (s : Nat → Nat)
    (inRange : ∀ i, i < n → s i < k)
    (preserve : ∀ i j, i < n → j < n → adj m' i j = true → adj m (s i) (s j) = true)
    (colorable : threeCol k m = true) : threeCol n m' = true := by
  obtain ⟨f, bound, proper⟩ := (as_coloring k m).mp colorable
  exact (as_coloring n m').mpr ⟨fun u => f (s u), fun u hu => bound (s u) (inRange u hu),
    fun u v hu hv e => proper _ _ (inRange u hu) (inRange v hv) (preserve u v hu hv e)⟩

def reverseLabel (n i : Nat) : Nat := n - 1 - i

theorem reverse_in_range (n i : Nat) (hi : i < n) : reverseLabel n i < n := by
  unfold reverseLabel
  omega

theorem reverse_involution (n i : Nat) (hi : i < n) : reverseLabel n (reverseLabel n i) = i := by
  unfold reverseLabel
  omega

-- R' is a reversed labeling of R when its adjacency table satisfies `edges`.
theorem threeCol_reverse (n m m' : Nat)
    (edges : ∀ i j, i < n → j < n →
      adj m' i j = adj m (reverseLabel n i) (reverseLabel n j)) :
    threeCol n m' = threeCol n m := by
  have forward : threeCol n m = true → threeCol n m' = true :=
    threeCol_pullback n n m m' (reverseLabel n) (reverse_in_range n)
      (by intro i j hi hj h; rwa [← edges i j hi hj])
  have back : threeCol n m' = true → threeCol n m = true :=
    threeCol_pullback n n m' m (reverseLabel n) (reverse_in_range n) (by
      intro i j hi hj h
      rw [edges _ _ (reverse_in_range n i hi) (reverse_in_range n j hj),
        reverse_involution n i hi, reverse_involution n j hj]
      exact h)
  cases h : threeCol n m <;> cases h' : threeCol n m' <;> simp_all

-- A second run may turn 'no' into 'yes', but cannot create a false positive.
theorem twoOrders_sound (T : List Rule) (r n m m' : Nat)
    (edges : ∀ i j, i < n → j < n →
      adj m' i j = adj m (reverseLabel n i) (reverseLabel n j))
    (sound : ∀ p, answer n r p T = true → threeCol n p = true)
    (accepts : (answer n r m T || answer n r m' T) = true) : threeCol n m = true := by
  have either : answer n r m T = true ∨ answer n r m' T = true := by
    simpa only [Bool.or_eq_true] using accepts
  rcases either with original | reversed
  · exact sound m original
  · exact (threeCol_reverse n m m' edges).symm.trans (sound m' reversed)

-- A coloring of each block can be glued when no edge crosses their boundary.
theorem threeCol_split (k l m m₁ m₂ : Nat)
    (left : ∀ i j, i < k → j < k → adj m i j = true → adj m₁ i j = true)
    (right : ∀ i j, k ≤ i → i < k+l → k ≤ j → j < k+l →
      adj m i j = true → adj m₂ (i-k) (j-k) = true)
    (separated : ∀ i j, i < k+l → j < k+l →
      ((i < k ∧ k ≤ j) ∨ (k ≤ i ∧ j < k)) → adj m i j = false)
    (a : threeCol k m₁ = true) (b : threeCol l m₂ = true) : threeCol (k+l) m = true := by
  obtain ⟨f, fb, fp⟩ := (as_coloring k m₁).mp a
  obtain ⟨g, gb, gp⟩ := (as_coloring l m₂).mp b
  refine (as_coloring (k+l) m).mpr ⟨fun i => if i < k then f i else g (i-k), ?_, ?_⟩
  · intro i hi
    by_cases h : i < k
    · simpa [h] using fb i h
    · simpa [h] using gb (i-k) (by omega)
  · intro i j hi hj e
    by_cases a : i < k <;> by_cases b : j < k
    · simpa [a,b] using fp i j a b (left i j a b e)
    · have impossible := separated i j hi hj (Or.inl ⟨a, by omega⟩)
      simp [e] at impossible
    · have impossible := separated i j hi hj (Or.inr ⟨by omega, b⟩)
      simp [e] at impossible
    · simpa [a,b] using gp (i-k) (j-k) (by omega) (by omega) (right i j (by omega) hi (by omega) hj e)

end EqualBench.OrderPortfolio
