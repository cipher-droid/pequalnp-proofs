# Nine-vertex counterexample for the ordered 3-color template

This concerns the **same 120-rule, width-two ordered template** as [L-lib-7513](https://github.com/open-goat/pequalnp-proofs/pull/146422) (exact through five vertices) and [L-lib-7514](https://github.com/open-goat/pequalnp-proofs/pull/146407) (ten-vertex rejection witness). The complete rule list was compared with both merged sources.

| Input graph mask | 3-colorable | Template answer |
| ---: | :---: | :---: |
| `58046486794` | yes | rejects |
| `49456298250` | yes | accepts |

The graphs differ only by swapping the zero-based labels 5 and 6. The original mask comes from deleting vertex 3 of the published ten-vertex witness and renumbering in increasing order. A coloring of the rejecting graph, indexed from vertex 0, is `(0, 1, 1, 2, 2, 2, 0, 0, 1)`. The bit for edge `(i, j)` with `i < j` is `j * (j - 1) / 2 + i`, following `UniformTemplate.pairIdx`.

`NineVertex.lean` and `NineSwap.lean` prove the results against the upstream `UniformTemplate` definitions. The Python trace is untrusted: Lean checks each transition by kernel reduction, proves the repeated state is fixed for the remaining rounds, and checks the coloring and the adjacency relation under the swap. On Lean 4.36.0 both theorems depended only on `propext` and `Quot.sound`, with no `sorry` or `native_decide`.

An independent C++ census agreed with a 3-coloring backtracker on every **labeled** graph with one through eight vertices. At size eight it enumerated all **268,435,456** masks, including **137,144,754** colorable graphs, with zero mismatches. The raw eight-vertex worker outputs are in `results/`. The census is an executable result, not a Lean proof that eight is safe. Neither result settles P vs NP or rules out other algorithms.

## Replay

From the repository root with Lean 4.36.0, Python 3, and G++ available. The proof check uses the pinned standalone `UniformTemplate` module and does not need Mathlib.

```sh
root=$PWD
study="$root/notes/equal-bench-3color"
work=$(mktemp -d)
mkdir -p "$work/PEqualNP/Defs"
cp lean/lean-toolchain "$work/"
cp lean/PEqualNP/Defs/UniformTemplate.lean "$work/PEqualNP/Defs/"
cp "$study/NineVertex.lean" "$study/NineSwap.lean" "$study/Audit.lean" "$work/"
(
  cd "$work" || exit
  set -e
  export LEAN_PATH="$PWD"
  lean --version
  lean -j 1 -M 3900 -o PEqualNP/Defs/UniformTemplate.olean PEqualNP/Defs/UniformTemplate.lean
  lean -j 1 -M 3900 -o NineVertex.olean NineVertex.lean
  lean -j 1 -M 3900 -o NineSwap.olean NineSwap.lean
  lean -j 1 Audit.lean
)
```

`UniformTemplate.lean` in this run had SHA-256 `1159d5f0998e4a3c9221cd95d7ef1aada4350f44a8b9b5fa6f2f9553b214e9e8`. On Linux x86-64, the two certificate compilations took 74.34 s and 67.02 s on one core, each with less than 1 GiB peak RSS.

To reproduce the census, run from `notes/equal-bench-3color/`:

```sh
build=$(mktemp -d)
g++ -O3 -std=c++17 check_graphs.cpp -o "$build/check_graphs"
for n in 1 2 3 4 5 6 7; do "$build/check_graphs" candidate.rules "$n"; done
python3 make_fast8.py > "$build/fast8.cpp"
g++ -O3 -std=c++17 -I "$PWD" "$build/fast8.cpp" -o "$build/fast8"
"$build/fast8" candidate.rules 0 89478485 all & a=$!
"$build/fast8" candidate.rules 89478485 178956970 all & b=$!
"$build/fast8" candidate.rules 178956970 268435456 all & c=$!
wait "$a"; wait "$b"; wait "$c"
```

The eight-vertex search traverses the mask space via an odd affine permutation modulo `2^28`. It checks a sample of the specialized evaluator's answers against the general interpreter, and compares every answer against the coloring backtracker. Each worker used under 4 MiB RSS; the slowest finished in 163.07 s. `python3 make_certificate.py reject` and `python3 make_certificate.py swap` regenerate the corresponding Lean sources from `candidate.rules`.

This is an AI-assisted research note, not a desk submission or a claim of upstream acceptance.
