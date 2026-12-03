import ReverseMask
import PEqualNP.Outside.L_lib_7508

namespace EqualBench.OrderPortfolio

open PEqualNP.UniformTemplate

def candidate : List Rule := [.prev 120, .prev 79, .prev 83, .prev 86, .prev 93, .prev 96, .prev 99, .eq 1 2, .lt 2 1, .E 1 2, .not 1, .not 2, .ex 1 5, .or 5 6, .or 14 7, .not 15, .ex 1 16, .not 17, .and 8 5, .ex 1 19, .and 10 20, .ex 2 21, .or 5 22, .not 23, .ex 1 24, .and 11 18, .and 11 17, .or 12 13, .and 27 28, .and 29 25, .not 25, .and 29 31, .not 4, .and 8 33, .ex 1 34, .and 9 35, .ex 2 36, .not 37, .and 33 38, .ex 1 39, .and 27 2, .not 13, .and 42 40, .and 41 43, .and 8 39, .ex 1 45, .and 10 46, .ex 2 47, .not 48, .and 3 49, .or 50 39, .and 8 24, .ex 1 52, .and 9 53, .ex 2 54, .not 55, .and 24 56, .and 8 6, .ex 1 58, .and 10 59, .ex 2 60, .and 16 61, .and 8 7, .ex 1 63, .and 10 64, .ex 2 65, .and 16 66, .or 62 67, .ex 1 68, .not 69, .and 8 16, .ex 1 71, .and 9 72, .ex 2 73, .not 74, .and 16 75, .and 70 76, .or 67 77, .or 2 26, .and 26 12, .and 26 2, .and 80 5, .or 3 82, .and 81 39, .or 82 84, .or 4 85, .or 1 32, .or 87 30, .and 88 5, .and 30 57, .and 44 51, .or 90 91, .or 89 92, .and 87 6, .and 32 78, .or 94 95, .and 87 7, .and 32 62, .or 97 98, .or 93 96, .or 100 99, .not 101, .ex 1 102, .not 103, .and 8 93, .ex 1 105, .and 93 106, .and 8 96, .ex 1 108, .and 96 109, .or 107 110, .and 8 99, .ex 1 112, .and 99 113, .or 111 114, .and 10 115, .ex 1 116, .ex 2 117, .not 118, .and 104 119]

def detects (n m : Nat) : Bool := acceptsEither n 2 m candidate

theorem detects_sound (n m : Nat) (hn : 1 ≤ n) (yes : detects n m = true) :
    threeCol n m = true :=
  acceptsEither_sound n 2 m candidate (fun p h => PEqualNP.Outside.L_lib_7508.2 n p hn h) yes

theorem detectsSplit_sound (k l m m₁ m₂ : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (left : ∀ i j, i < k → j < k → adj m i j = true → adj m₁ i j = true)
    (right : ∀ i j, k ≤ i → i < k+l → k ≤ j → j < k+l →
      adj m i j = true → adj m₂ (i-k) (j-k) = true)
    (separated : ∀ i j, i < k+l → j < k+l →
      ((i < k ∧ k ≤ j) ∨ (k ≤ i ∧ j < k)) → adj m i j = false)
    (a : detects k m₁ = true) (b : detects l m₂ = true) : threeCol (k+l) m = true :=
  threeCol_split k l m m₁ m₂ left right separated (detects_sound k m₁ hk a) (detects_sound l m₂ hl b)

example : reverseMask 9 58046486794 = 25800154339 := by decide +kernel

example : reverseMask 10 29701506797642 = 15396983938275 := by decide +kernel

end EqualBench.OrderPortfolio
