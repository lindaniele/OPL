# OperatorPrecedenceLanguages

A Lean 4 / Mathlib formalization of operator precedence languages (OPL).

## Layout (as of now)

## Modules

| File | Content |
|---|---|
| `Alphabet` | Sec. I.1: matrices, chains, depth, compatible words |
| `Automaton` | Sec. I.2: OPA, moves, acceptance, supports, determinism |
| `Validation` | the paper's example, as a check of the definitions |
| `Locality` | runs on a relative stack |
| `RunSupport` | runs and supports |
| `Product`, `Union` | product and disjoint union of automata |
| `Forcing` | the matrix forces the moves |
| `MaxLang` | on compatible words a run is never stuck |
| `ExtendMatrix` | extension of the matrix |
| `Statements` | the statements of the paper, put together |
| `Counterexamples` | infinite alphabets |
| `DetExtension`, `DetUpper` | lower and upper bound |

## Modelling decisions

Choices the paper leaves open or that Lean requires. They are marked
`DECISIONE n` in the code. Some numbers are missing because they concern parts
that are not here.

| n | Decision | Why | File |
|---|---|---|---|
| 1 | `#` is `none`, so Σ ∪ {#} is `Option α` | At the end of the word the next symbol is `none`, that is `#`: there is no special case for the last moves. | `Alphabet` |
| 2 | A cell of the matrix is empty or holds one relation | The paper has sets of relations with at most one element. Here conflict-freeness is true by construction and is never a hypothesis. | `Alphabet` |
| 3 | Chains are indexed by a bound on their depth: `ChainD d` is "chain of depth ≤ d" | A chain contains a list of chains, a recursion that Lean handles badly. With the bound, the paper's induction on the depth is an ordinary induction on a number. | `Alphabet` |
| 4 | Transitions are relations: q ∈ δ(p, a) is a proposition | Determinism (Def. I.2.3) becomes "q exists and is unique", and no finite sets are needed. | `Automaton` |
| 5 | The top of the stack is the head of the list | Only notation: in the paper the top is on the right. | `Automaton` |
| 6 | The final `#` is not in the input: the end of the word stands for it | Configurations without `#`, or with `#` in the middle, do not exist. | `Automaton` |
| 7 | An OPL is recognized with finitely many states | Def. I.2.1 only says "a set of states". With infinitely many, a state could store the whole word: over one letter with a total matrix, every language would be an OPL. | `Automaton` |
| 14 | M₁ ∪ M₂ takes the cell of M₁ where it is defined, otherwise that of M₂ | A cell cannot hold two relations (2), so a union with conflicts cannot be written. For compatible matrices, the only case used, it is the union of the paper. | `Statements` |
| 17 | A support carries the precedences of its chain, but does not require M(a, b) ≠ ∅ for the outer symbols a, b | Transitions alone are not enough: an automaton may have those for `n n` and reject it, because M(n, n) = ∅. The outer cell is left out because no move over the body reads it. | `Automaton` |
| 18 | In Def. I.1.6(ii) the symbols a₀ and aₙ₊₁ are those next to the body in `#w#` | If they were arbitrary, the condition would be stronger than the paper's: a word could be incompatible because of symbols that do not occur in it. | `Alphabet` |
| 22 | The alphabet is finite only in the statements that need it | It is needed to extend the matrix, because the state records letters, and hence for the union, which is false over an infinite alphabet. The intersection over M₁ ∩ M₂ does not need it. | `Statements` |
| 23 | The product automaton runs over M₁ ∩ M₂ | Over M₁ ∪ M₂ it accepts too much: a word may use a cell of M₂ where the first automaton could not move. M₁ ∩ M₂ is contained in M₁ ∪ M₂, as Statement I.1.1 asks. | `Product` |
| 24 | The extended automaton does not guess the next letter; it remembers the symbols popped since the last letter, and the next push or shift checks them | A pop does not see the next letter, so it cannot check its own cell. This takes more states than the paper's construction, but a deterministic automaton stays deterministic, up to one sink state. | `ExtendMatrix` |
| 25 | `# ≐ #` is part of the alphabet (it replaces decision 19, where M(#, #) ≠ ∅ was a hypothesis) | The paper does not fix M(#, #) and no move reads it, but a chain `#[w]#` and the compatibility of a nonempty word require it to be nonempty. | `Alphabet` |

## Not formalized here

Complement, Statements I.1.2 and I.1.3, determinization (Theorem I.2.4),
complexity (Sec. I.2.3), grammars (Sec. I.3), logic (Sec. I.4), and ω-words
(Part II).

## Build
Requires [elan](https://github.com/leanprover/elan). The versions of Lean and
Mathlib are fixed by `lean-toolchain` and `lake-manifest.json`.

```sh
lake update        # fetch Mathlib and write lake-manifest.json
lake exe cache get # download the prebuilt Mathlib oleans (a few GB)
lake build
```

If `lake update` pulls a Mathlib revision built for a different Lean release,
align `lean-toolchain` with the one shipped by that revision.

To see the axioms a theorem depends on, add at the end of a file that imports it:

```lean
#print axioms OPL.DetExtension.card_ge_of_det_ext
```

## btw, how is a proof done in Lean?

A statement is a type, a proof of it is a term if that type
```theorem name (hypotheses) : statement := proof``` asks Lean to check that porrf has type `statement` through the kernel