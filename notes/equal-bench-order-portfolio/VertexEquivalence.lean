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

private theorem start_matches (n : Nat) : Matches (candidate.map fun _ => 0) (start n) := by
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

end EqualBench.VertexRound
