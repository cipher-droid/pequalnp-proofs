import PendantMask

open PEqualNP.UniformTemplate

open EqualBench.OrderPortfolio

-- Concrete mask values: K4 is bits 0..5 (= 63); vertex v adds bit v*(v-1)/2.
example : pendantMask 4 = 63 := by decide
example : pendantMask 5 = 127 := by decide
example : pendantMask 6 = 1151 := by decide

-- Sample adjacency facts for the six-vertex family.
example : adj (pendantMask 6) 2 3 = true := by decide
example : adj (pendantMask 6) 0 5 = true := by decide
example : adj (pendantMask 6) 1 5 = false := by decide
example : adj (pendantMask 6) 4 5 = false := by decide

/-- The compiled mask and `adj` reproduce the closed form on the first ten sizes. -/
def pendantAgrees (n : Nat) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    adj (pendantMask n) i j ==
      decide (i ≠ j ∧ ((i < 4 ∧ j < 4) ∨ (i = 0 ∧ 4 ≤ j) ∨ (j = 0 ∧ 4 ≤ i)))

#eval (List.range 10).all pendantAgrees
