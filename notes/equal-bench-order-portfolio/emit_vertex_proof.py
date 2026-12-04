"""Emit a checked dataflow trace from the posted ordered template's literal rules."""

from pathlib import Path


ROOT = Path(__file__).resolve().parent
HEAD = ROOT / "VertexProofHeader.lean.inc"
SLOTS = {79: "triedBase", 83: "base", 86: "tried", 93: "first", 96: "second", 99: "third", 120: "accepted"}
TRANSPOSE = {20: 5, 35: 33, 46: 39, 53: 24, 59: 6, 64: 7, 72: 16, 106: 93, 109: 96, 113: 99}
NEIGHBOR = {22: 5, 48: 39, 61: 6, 66: 7}
EARLIER = {37: 33, 55: 24, 74: 16}


class Emitter:
    """Track whether each derived relation is global, unary, or genuinely binary."""

    def __init__(self) -> None:
        self.kind: dict[int, str] = {}

    def lifted(self, i: int) -> str:
        op = {"b": "const (n := n)", "x": "row", "y": "col", "r": ""}[self.kind[i]]
        return f"({op} q{i})" if op else f"q{i}"

    def define(self, i: int, kind: str, rhs: str, proof: str) -> None:
        self.kind[i] = kind
        ty = {"b": "Bool", "x": "USet n", "y": "USet n", "r": "Rel n"}[kind]
        print(f"  let q{i} : {ty} := {rhs}")
        print(f"  have h{i} : Fits (stepAt n m raw {i}) {self.lifted(i)} :=\n    {proof}")

    def binary(self, i: int, a: int, b: int, op: str) -> None:
        ka, kb = self.kind[a], self.kind[b]
        bf, uf, rf, lemma = {
            "and": ("&&", "both", "cap", "binaryAt"),
            "or": ("||", "either", "cup", "eitherAt"),
        }[op]
        if ka == kb == "b":
            kind, rhs = "b", f"q{a} {bf} q{b}"
        elif ka == kb and ka in ("x", "y"):
            kind, rhs = ka, f"{uf} q{a} q{b}"
        elif ka == "b" and kb in ("x", "y"):
            kind, rhs = kb, f"gate q{a} q{b}" if op == "and" else f"fun v => q{a} || q{b} v"
        elif kb == "b" and ka in ("x", "y"):
            kind, rhs = ka, f"fun v => q{a} v {bf} q{b}"
        else:
            kind, rhs = "r", f"{rf} {self.lifted(a)} {self.lifted(b)}"
        self.define(i, kind, rhs, f"{lemma} (i := {i}) (by rfl) (by decide) h{a} h{b}")

    def quantified(self, i: int, axis: int, ref: int) -> None:
        lemma = "exXAt" if axis == 1 else "exYAt"
        proof = f"{lemma} (i := {i}) (by rfl) (by decide) h{ref}"
        if i in TRANSPOSE:
            prev = TRANSPOSE[i]
            self.define(i, "y", f"q{prev}", f"castFit ({proof}) (exX_diagonal q{prev})")
        elif i in NEIGHBOR:
            prev = NEIGHBOR[i]
            self.define(i, "x", f"neighbors m q{prev}", f"castFit ({proof}) (visited_neighbor m q{prev})")
        elif i in EARLIER:
            prev = EARLIER[i]
            self.define(i, "x", f"hasSmaller q{prev}", f"castFit ({proof}) (earlier_vertex q{prev})")
        elif (axis, self.kind[ref]) in ((1, "x"), (2, "y")):
            self.define(i, "b", f"someVertex q{ref}", proof)
        elif i == 117 and axis == 1:
            self.define(i, "y", f"fun y => someVertex (fun x => q{ref} x y)", proof)
        else:
            raise ValueError((i, axis, ref, self.kind[ref]))

    def rule(self, i: int, op: str, a: int, b: int) -> None:
        if op == "prev":
            field = SLOTS[a]
            self.define(i, "b" if a in (79, 120) else "x", f"s.{field}",
                        f"prevAt (i := {i}) (by rfl) (by decide) h.{field}")
        elif (op, a, b) in (("eq", 1, 2), ("lt", 2, 1), ("E", 1, 2)):
            rhs, proof = {"eq": ("diag", "diagAt"), "lt": ("orderRev", "orderAt"), "E": ("edgeRel m", "edgeAt")}[op]
            self.define(i, "r", rhs, f"{proof} (i := {i}) (by rfl) (by decide)")
        elif op in ("and", "or"):
            self.binary(i, a, b, op)
        elif op == "not":
            kind = self.kind[a]
            rhs = {"b": f"!q{a}", "x": f"without q{a}", "y": f"without q{a}", "r": f"compl q{a}"}[kind]
            self.define(i, kind, rhs, f"notAt (i := {i}) (by rfl) (by decide) h{a}")
        elif op == "ex":
            self.quantified(i, a, b)
        else:
            raise ValueError((i, op, a, b))


def main() -> None:
    rules = (ROOT / "candidate.rules").read_text().splitlines()
    assert len(rules) == 120
    print(HEAD.read_text().rstrip())
    print("""
-- For arbitrary bitsets satisfying the seven live-register invariants, the next
-- literal round encodes exactly the next state of the graph-level machine.
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
theorem round_matches {n m : Nat} {raw : List Nat} {s : State n} (h : Matches raw s) :
    Matches (PEqualNP.UniformTemplate.round n 2 m candidate raw) (step m s) := by""")
    e = Emitter()
    for i, line in enumerate(rules, 1):
        op, a, b = line.split()
        e.rule(i, op, int(a), int(b))
    print("  exact ⟨h79, h83, h86, h93, h96, h99, h120⟩")
    print("""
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

end EqualBench.VertexRound""")


if __name__ == "__main__":
    main()
