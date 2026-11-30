/- +++++
  OPL/Validation.lean

  A check of the definitions on the paper's own example: the arithmetic
  alphabet of Example 1 (`exprAlph`, Fig. I.1.3), the automaton of
  Fig. I.2.1 (`figI21`) and its run on `n + n × (n + n)` (`figI21_run`),
  which reproduces the table of the figure move by move, stack included. If
  `Step` were wrong, it would not typecheck.

  Restored unchanged from `OPL/Examples.lean` of the branch `main`, with the
  same names (namespace `Examples`). The rest of that file is on `main`.
-/
import OPL.Automaton

namespace OPL
namespace Examples

open Relation

/-- the alphabet ofExample 1. `lpar`/`rpar` are the paer's `L`/`M` (it uses those
so as not to overload the parens) -/
inductive Sym where
  | n | plus | times | lpar | rpar
  deriving DecidableEq, Repr

open Sym

/-- the OPM of Fig. I.1.3.
so that `#[x]#` is a
chain; no move of the utomaton ever looks at it (push reads a real char, shift and
pop hae a symbol on top of the stack). set to `≐` here ,,my choice, not the
paper's -/
def exprM : Option Sym → Option Sym → Option Prec
  | none, none => some .eq  -- # ≐ #
  | none, some _ => some .lt  -- # ⋖ a
  | some _, none => some .gt  -- a ⋗ #
  | some a, some b =>
    match a, b with
    -- row of +
    | plus, plus => some .gt
    | plus, times => some .lt
    | plus, lpar => some .lt
    | plus, rpar => some .gt
    | plus, n => some .lt
    -- row of ×
    | times, plus => some .gt
    | times, times => some .gt
    | times, lpar => some .lt
    | times, rpar => some .gt
    | times, n => some .lt
    -- row of L, the open parenthesis
    | lpar, plus => some .lt
    | lpar, times => some .lt
    | lpar, lpar => some .lt
    | lpar, rpar => some .eq
    | lpar, n => some .lt
    -- row of M, the closed parenthesis
    | rpar, plus => some .gt
    | rpar, times => some .gt
    | rpar, rpar => some .gt
    | rpar, _ => none
    -- row of n
    | n, plus => some .gt
    | n, times => some .gt
    | n, rpar => some .gt
    | n, _ => none

def exprAlph : OPAlphabet Sym where
  M := exprM
  sharp_left _ := rfl
  sharp_right _ := rfl
  sharp_sharp := rfl

/-! ## the automaton of Fig. I.2.1

CAREFUL: rebuilt from the computationtrace printed in Fig. I2.1 (stack / state /
remaining input column). it has exactly the
transitions that computation exercises andnothing else. final states are `q1` and
`q3`: `q3` is where the rn of the figure ends, `q1` is there o accept a single
`n`. to be checked aainst the original figure before using it for anything more
thn a test. -/

inductive St where
  | q0 | q1 | q2 | q3
  deriving DecidableEq, Repr

open St

-- (p, a, q):  q ∈ δ_push(p, a)
def pushT : List (St × Sym × St) :=
  [(q0, n, q1), (q1, plus, q0), (q1, times, q0),
   (q0, lpar, q2), (q2, n, q3), (q3, plus, q2)]

-- (p, a, q):  q ∈ δ_shift(p, a)
def shiftT : List (St × Sym × St) :=
  [(q3, rpar, q3)]

-- (q, p, r):  r ∈ δ_pop(q, p)
def popT : List (St × St × St) :=
  [(q1, q0, q1), (q3, q2, q3), (q3, q3, q3), (q3, q0, q3), (q3, q1, q3)]

def figI21 : OPA Sym St where
  G := exprAlph
  I := {q | q = q0}  -- I = {q0}
  F := {q | q = q1 ∨ q = q3}  -- F = {q1, q3}
  push p a q := (p, a, q) ∈ pushT
  shift p a q := (p, a, q) ∈ shiftT
  pop p r q := (p, r, q) ∈ popT

-- decidabiity instances: witout thm `decide` doesn't get through the `OPA.push`
-- projection applied to a sructure literal
-- membership in a finite table can be computed, so `decide` works on the transitions
instance(p : St) (a : Sym) (q : St) : Decidable (figI21.push p a q) :=
  inferInstanceAs (Decidable ((p, a, q) ∈ pushT))

instance (p : St) (a : Sym) (q : St) : Decidable (figI21.shift p a q) :=
  inferInstanceAs (Decidable ((p, a, q) ∈ shiftT))

instance (p r q : St) : Decidable (figI21.pop p r q) :=
  inferInstanceAs (Decidable ((p, r, q) ∈ popT))

/-- the expresion `n + n × Ln + nM` of Fig. I.2.1 is accepted. the 17 steps are
exactly the rows of the table in thefigure -/
-- n + n × L n + n M ∈ L(A)
theorem figI21_run :
    Accepts figI21 [n, plus, n, times, lpar, n, plus, n, rpar] := by
  -- from q0 ∈ I to q3 ∈ F;  the run is left to build, move by move
  refine ⟨q0, q3, rfl, Or.inr rfl, ?_⟩
  -- ⊥ ⋖ n, push: stack [n,q0]
  -- in each move:  rfl = the cell of the matrix,  decide = the transition is in the table
  refine ReflTransGen.head (Step.push (q := q1) rfl (by decide)) ?_
  -- n ⋗ +, pop: stack ⊥
  refine ReflTransGen.head (Step.pop (r := q1) rfl (by decide)) ?_
  -- ⊥ ⋖ +, push: stack [+,q1]
  refine ReflTransGen.head (Step.push (q := q0) rfl (by decide)) ?_
  -- + ⋖ n, push: stack [+,q1][n,q0]
  refine ReflTransGen.head (Step.push (q := q1) rfl (by decide)) ?_
  -- n ⋗ ×, pop: stack [+,q1]
  refine ReflTransGen.head (Step.pop (r := q1) rfl (by decide)) ?_
  -- + ⋖ ×, push: stack [+,q1][×,q1]
  refine ReflTransGen.head (Step.push (q := q0) rfl (by decide)) ?_
  -- × ⋖ L, push: stack [+,q1][×,q1][L,q0]
  refine ReflTransGen.head (Step.push (q := q2) rfl (by decide)) ?_
  -- L ⋖ n, push: stack …[L,q0][n,q2]
  refine ReflTransGen.head (Step.push (q := q3) rfl (by decide)) ?_
  -- n ⋗ +, pop: stack …[L,q0]
  refine ReflTransGen.head (Step.pop (r := q3) rfl (by decide)) ?_
  -- L ⋖ +, push: stack …[L,q0][+,q3]
  refine ReflTransGen.head (Step.push (q := q2) rfl (by decide)) ?_
  -- + ⋖ n, push: stack …[+,q3][n,q2]
  refine ReflTransGen.head (Step.push (q := q3) rfl (by decide)) ?_
  -- n ⋗ M, pop: stack …[L,q0][+,q3]
  refine ReflTransGen.head (Step.pop (r := q3) rfl (by decide)) ?_
  -- + ⋗ M, pop: stack [+,q1][×,q1][L,q0]
  refine ReflTransGen.head (Step.pop (r := q3) rfl (by decide)) ?_
  -- L ≐ M, shift: stack [+,q1][×,q1][M,q0]
  refine ReflTransGen.head (Step.shift (r := q3) rfl (by decide)) ?_
  -- M ⋗ #, pop: stack [+,q1][×,q1]
  refine ReflTransGen.head (Step.pop (r := q3) rfl (by decide)) ?_
  -- × ⋗ #, pop: stack [+,q1]
  refine ReflTransGen.head (Step.pop (r := q3) rfl (by decide)) ?_
  -- + ⋗ #, pop: stack ⊥
  refine ReflTransGen.head (Step.pop (r := q3) rfl (by decide)) ?_
  exact ReflTransGen.refl  -- no move left: stack ⊥, input #

end Examples
end OPL
