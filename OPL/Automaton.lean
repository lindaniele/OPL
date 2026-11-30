/-
  OPL/Automton.lean
  sec I.2: operator precedence automata, operational semantics, accepted
  language, suports, determinism. Def. I.2.1, I.2.2, I.2.3.
-/
import Mathlib.Logic.Relation
import OPL.Alphabet

namespace OPL

variable {α : Type}

/-! ## OP automata (Def. I.2.1)

DECISIONE 4, δ kept reltional. the paper uses `δ : Q × (Σ ∪ Q) → ℘(Q)`. here the
three tranition functions stay relations `… → Prop`: statements stay
propositional and te deterministic version is just uniqueness (`∃!`), which is
literally Def. I.2.3. the *sets* of staes (`I`, `F`) are `Set Q` instead, direct
rendering of `℘(Q)`. `Fintype` only shows up wher states actually get counted
(Thm I.2.4). -/

/-- nondeterministic operator precedence automaton -/
structure OPA (α : Type) (Q : Type) where
  G : OPAlphabet α  -- (Σ, M)
  I : Set Q  -- I ⊆ Q
  F : Set Q  -- F ⊆ Q
  push : Q → α → Q → Prop  -- push p a q:   q ∈ δ_push(p, a)
  shift : Q → α → Q → Prop  -- shift p a q:  q ∈ δ_shift(p, a)
  pop : Q → Q → Q → Prop  -- pop q p r:    r ∈ δ_pop(q, p),  with p the state popped from the stack

variable {Q : Type}

/-! ## configurations and semantics

DECISIONE 5, stack rientation. the paper wites the stack with the top on the
*right* (`Π[a,p]`), here the top is the *head* of the list. only notational
divergence from the text,keep it in ind when porting proofs.

DECISIONE 6, the final `#` is not in the input. a configuration in the paper has
third component in `Σ*#`; here the intpu is a `List α` and the final `#` is just
the end ìof the list, `nextSymbol [] = none`. so malformed cofigurations (no `#`,
or a `#` in the middle) aren't even representable. -/

/-- stack is a string Π over `Γ* = (Σ × Q)*`, top at the head. empty stack = `⊥` -/
abbrev Stack (α Q : Type) := List (α × Q)

/-- `symbol(Π)`: gives `#` (ie `none`) when the stack is just `⊥` -/
def topSymbol : Stack α Q → Option α
  | [] => none  -- symbol(⊥) = #
  | (a, _) :: _ => some a  -- symbol(Π[a,p]) = a

/-- next input char, `none` is the final `#` -/
def nextSymbol : List α → Option α
  | [] => none
  | a :: _ => some a

/-- configuration `⟨Π, q, w⟩` -/
structure Config (α Q : Type) where
  stack : Stack α Q  -- Π
  state : Q  -- q
  input : List α  -- w  (the final # is left out)

/-- the three moves (Def. I.2.1) -/
inductive Step (A : OPA α Q) : Config α Q → Config α Q → Prop
  -- top(Π) ⋖ a,  q ∈ δ_push(p, a)   ⟹   ⟨Π, p, ax⟩ ⊢ ⟨Π[a,p], q, x⟩
  | push {S p q a x} : /- push stores the state it leaves, so the new stack symbol has the same state-/
      A.G.M (topSymbol S) (some a) = some .lt →
      A.push p a q →
      Step A ⟨S, p, a :: x⟩ ⟨(a, p) :: S, q, x⟩
  -- a ≐ b,  r ∈ δ_shift(q, b)   ⟹   ⟨Π[a,p], q, bx⟩ ⊢ ⟨Π[b,p], r, x⟩
  | shift {S p q r a b x} : /- shift changes the lettere and keeps the stored state-/
      A.G.M (some a) (some b) = some .eq →
      A.shift q b r →
      Step A ⟨(a, p) :: S, q, b :: x⟩ ⟨(b, p) :: S, r, x⟩
  -- a ⋗ next(w),  r ∈ δ_pop(q, p)   ⟹   ⟨Π[a,p], q, w⟩ ⊢ ⟨Π, r, w⟩
  | pop {S p q r a w} : /- pop does not consume input-/
      A.G.M (some a) (nextSymbol w) = some .gt →
      A.pop q p r →
      Step A ⟨(a, p) :: S, q, w⟩ ⟨S, r, w⟩

/-- refl-trans ìclosure of `Step`, Mathlib's `ReflTransGen`. constructors are
`Relation.ReflTransGen.refl` and `.tail` (which *appends* a step); to *prepend* one,
like the example runs do, use `Relation.ReflTransGen.head` -/
abbrev Steps (A : OPA α Q) : Config α Q → Config α Q → Prop :=  -- c ⊢* c'
  Relation.ReflTransGen (Step A)

-- c₁ ⊢* c₂  and  c₂ ⊢* c₃   ⟹   c₁ ⊢* c₃
theorem Steps.trans {A : OPA α Q} {c₁ c₂ c₃ : Config α Q} :
    Steps A c₁ c₂ → Steps A c₂ c₃ → Steps A c₁ c₃ :=
  Relation.ReflTransGen.trans  -- a run is a chain of moves: chains can be joined

/-- `w ∈ L(A)` (Def. I.2.1) -/
def Accepts (A : OPA α Q) (w : List α) : Prop :=
  ∃ qi qf, qi ∈ A.I ∧ qf ∈ A.F ∧ Steps A ⟨[], qi, w⟩ ⟨[], qf, []⟩  -- ⟨⊥, qi, w#⟩ ⊢* ⟨⊥, qf, #⟩

/-- language recognized by `A` -/
def lang (A : OPA α Q) : Language α := {w | Accepts A w}  -- L(A)

/-- `L` is an OPL over `(Σ, M)` when some OPA on that alphabet recognizes it. the
state type is existentially quantified, see DECISIONE 7

 revised: the OPA must have **finitely many states** (DECISIONE 7, revised). -/
def IsOPL (G : OPAlphabet α) (L : Language α) : Prop :=
  -- L = L(A) for some A over M, with finitely many states
  ∃ (Q : Type) (_ : Finite Q) (A : OPA α Q), A.G = G ∧ ∀ w, w ∈ L ↔ Accepts A w

/-! DECISIONE 7, finitenìess of the state set. `IsOPL` quantifies over `Q : Type`
without asking it to e finite. for all the purely language-theoretic results of
Part I (closures, equivalence with grammars, MSO characterization) finiteness is
not needed, nd asking for i would mean dragging `Fintype` istances verywhere.
where cardinality does matter  the `2^O(s²)` bound of Thm I.2.4 — the `Fintype`
instance is aked for right there. to revisit if some proof turns out to use
finiteness in an essential way: then this is the first def to change. -/

/-! DECISIONE 7, revised on 2026-10-06.
The decision above was wrong, and `IsOPL` now asks for a finite set of
states. The alphabet is *not* assumed
finite here: `[Finite α]` is a hypothesis of the statements that need it
(DECISIONE 22). The runs-and-supports results (`OPL/RunSupport.lean`) hold
for any number of states and do not mention `IsOPL`. -/

/-! ## supports (Def. I.2.2)

a support is the run that reduces the body of a chain. indexed by depth like
`ChainD`, sam reason (DECISIONE 3).

one constructor is enough: the support of a *simple* chain (I.2.1) is the case
where all sub-boies are empty. -/

mutual

/-- `Support A d q x q'`: support of depth ≤ `d` for a chain with body `x`, from `q`
to `q'` (Def. I.2.2, eq. I.2.1 and I.2.2).
shape: process `x₀`, *push* `a₁`, process the `xᵢ` alternating with *shifts* of
`a₂ … aₙ`, then one *pop* whose label is exactly the state reache after `x₀` -/
inductive Support (A : OPA α Q) : Nat → Q → List α → Q → Prop
  -- q₀ ~x₀~> q₀' ,  push a = a₁ ,  q₁ ~x₁ a₂ … aₙ xₙ~> qₙ ,  pop with q₀'   ⟹   q₀ ↝ q'
  | intro {d q₀ x₀ q₀' a q₁ xs as qn q'} :
      SubRun A d q₀ x₀ q₀' →
      A.push q₀' a q₁ →
      Inner A d q₁ xs as qn →
      A.pop qn q₀' q' →
      Support A (d + 1) q₀ (x₀ ++ a :: weave xs as) q'

/-- a sub-bodyeither empty (state doesn't move), or a chain itself with its own
support -/
inductive SubRun (A : OPA α Q) : Nat → Q → List α → Q → Prop
  | empty {d q} : SubRun A d q [] q
  | chain {d q x q'} : Support A d q x q' → SubRun A d q x q'

/-- the `x₁ a₂ x₂ … aₙ xₙ` part of a support: sub-bodies alternating with shifts -/
inductive Inner (A : OPA α Q) : Nat → Q → List (List α) → List α → Q → Prop
  -- only the last sub-body xₙ is left
  | last {d q x q'} : SubRun A d q x q' → Inner A d q [x] [] q'
  -- read x, shift a, go on with the rest
  | cons {d q x q' a q'' xs as r} :
      SubRun A d q x q' →
      A.shift q' a q'' →
      Inner A d q'' xs as r →
      Inner A d q (x :: xs) (a :: as) r

end

/-- the paper's `q ↝ q'` fo body `x`, depth forgotten -/
def HasSupport (A : OPA α Q) (q : Q) (x : List α) (q' : Q) : Prop :=
  ∃ d, Support A d q x q'

/-! ## Supports for chains (Def. I.2.2, with the chain)

`Support` above records the transitions of a support and nothing else: it
never looks at the precedence matrix. The paper's notion is a support *for
a chain* `a₀[x]aₙ₊₁` (Def. I.2.2), and the difference matters: the same
transitions can support different chain structures of the same word, and
only the matrix decides which one the automaton follows
(`Examples.accepts_iff_support_false`).

DECISIONE 17 — a support for a chain, up to its outermost closing cell.
`ChainSupport A d a q x p b` is a `Support` whose shape is that of a chain
in context `a`, lookahead `b`, and which carries the precedence premises:
`a ⋖ a₁`, `aᵢ ≐ aᵢ₊₁`, `aₙ ⋗ b`, recursively in every sub-body. Two
choices the paper does not make explicitly:
* the outermost condition `M(a, b) ≠ ∅` of Def. I.1.4 is **not** required.
  A run over `x` never reads that cell (paper:842-843), so requiring it
  would make the correspondence with runs false (`Examples.unitAlph`: with
  `M(#, #) = ∅`, words are accepted but no word is a chain `#[w]#`);
* the closing conditions of the sub-chains are not stated separately,
  because the backbone relations of the enclosing level imply them: the
  context of `x₀` is `(a, a₁)` with `a ⋖ a₁`, that of `xᵢ` is `(aᵢ, aᵢ₊₁)`
  with `aᵢ ≐ aᵢ₊₁`, that of `xₙ` is `(aₙ, b)` with `aₙ ⋗ b`.
So every sub-body is a chain in the full sense, and the whole body is a
chain "up to its outermost closing cell": the premise of Def. I.1.6(ii).

The runs of `A` are characterized exactly by this notion
(`stepsAbove_iff_chainSupport`, OPL/RunSupport.lean). As for `Support`, the
index `d` bounds the depth. -/

mutual

/-- `ChainSupport A d a q x p b`: `q ↝ p` is a support of depth `≤ d` for
the chain with body `x`, context `a` and lookahead `b`, the outermost
condition `M(a, b) ≠ ∅` excepted (Def. I.2.2, eq. I.2.1-I.2.2;
DECISIONE 17). Shape: reduce `x₀`, push `c = a₁` (`a ⋖ a₁`), read
`x₁ a₂ … aₙ xₙ` through `ChainInner`, pop with label the state reached
after `x₀`. -/
inductive ChainSupport (A : OPA α Q) : Nat → Option α → Q → List α → Q → Option α → Prop
  | intro {d a q₀ x₀ q₀' c q₁ xs cs qn q' b} :
      ChainSubRun A d a q₀ x₀ q₀' (some c) →  -- x₀ is reduced, from q₀ to q₀'
      A.G.M a (some c) = some .lt →  -- a ⋖ a₁  (c = a₁)
      A.push q₀' c q₁ →  -- push a₁
      ChainInner A d c q₁ xs cs qn b →  -- read x₁ a₂ x₂ … aₙ xₙ, with aₙ ⋗ b
      A.pop qn q₀' q' →  -- pop, with the label q₀' stored by the push
      ChainSupport A (d + 1) a q₀ (x₀ ++ c :: weave xs cs) q' b

/-- A sub-body in context `a`, lookahead `b`: empty (the state does not
change), or a chain with its support. -/
inductive ChainSubRun (A : OPA α Q) : Nat → Option α → Q → List α → Q → Option α → Prop
  | empty {d a q b} : ChainSubRun A d a q [] q b
  | chain {d a q x q' b} : ChainSupport A d a q x q' b → ChainSubRun A d a q x q' b

/-- `ChainInner A d c q xs cs r b`: the part `x₁ a₂ x₂ … aₙ xₙ` of a chain
support, starting on the backbone symbol `c = a₁`. Each sub-body sits
between two backbone symbols; the last one sits between `aₙ` and the
lookahead `b`, and `aₙ ⋗ b` enables the final pop. -/
inductive ChainInner (A : OPA α Q) : Nat → α → Q → List (List α) → List α → Q → Option α → Prop
  -- only xₙ is left:  aₙ[xₙ]b  and  aₙ ⋗ b
  | last {d c q x q' b} :
      ChainSubRun A d (some c) q x q' b →
      A.G.M (some c) b = some .gt →
      ChainInner A d c q [x] [] q' b
  -- reduce x between c and c',  c ≐ c',  shift c',  go on from c'
  | cons {d c q x q' c' q'' xs cs r b} :
      ChainSubRun A d (some c) q x q' (some c') →
      A.G.M (some c) (some c') = some .eq →
      A.shift q' c' q'' →
      ChainInner A d c' q'' xs cs r b →
      ChainInner A d c q (x :: xs) (c' :: cs) r b

end

/-! ## deterministic automata (Def. I.2.3) -/

/-- an OPA is deterministic hwen `I` is a singleton and the three transitions are
total functions (paper: "the ranges of δpush, δshift and δpop are `Q` rather than
`℘(Q)`") -/
structure Deterministic (A : OPA α Q) : Prop where
  init : ∃! q, q ∈ A.I  -- I = {q₀}
  det_push : ∀ p a, ∃! q, A.push p a q  -- |δ_push(p, a)| = 1
  det_shift : ∀ p a, ∃! q, A.shift p a q  -- |δ_shift(p, a)| = 1
  det_pop : ∀ p r, ∃! q, A.pop p r q  -- |δ_pop(p, r)| = 1

end OPL
