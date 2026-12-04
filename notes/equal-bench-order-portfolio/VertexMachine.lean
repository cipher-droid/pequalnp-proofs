import RoundEncoding

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate

structure State (n : Nat) where
  triedBase : Bool
  base : USet n
  tried : USet n
  first : USet n
  second : USet n
  third : USet n
  accepted : Bool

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

structure Matches {n : Nat} (raw : List Nat) (s : State n) : Prop where
  triedBase : Fits (getRel raw 79) (const (n := n) s.triedBase)
  base : Fits (getRel raw 83) (row s.base)
  tried : Fits (getRel raw 86) (row s.tried)
  first : Fits (getRel raw 93) (row s.first)
  second : Fits (getRel raw 96) (row s.second)
  third : Fits (getRel raw 99) (row s.third)
  accepted : Fits (getRel raw 120) (const (n := n) s.accepted)

theorem visited_neighbor {n : Nat} (m : Nat) (a : USet n) :
    exY (cap (edgeRel m) (col a)) = row (neighbors m a) := rfl

theorem earlier_vertex {n : Nat} (a : USet n) :
    exY (cap orderRev (col a)) = row (hasSmaller a) := rfl

end EqualBench.VertexRound
