import VertexMachine
import PortfolioWitness

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio
open EqualBench.OrderPortfolio.Witness (getRel_round_at)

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
