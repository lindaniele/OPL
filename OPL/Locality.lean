/-
  OPL/Locality.lean

  Runs that leave the lower part of the stack alone, and the locality
  principle of OPLs.

  References: paper, Sec. I.2, the paragraph after Example 4
  (paper:834-847).
-/
import OPL.Automaton

namespace OPL

variable {α Q : Type}

/-! ## Relative stacks

The paper (paper:834-838) states that an OPA performs
`⟨Π, q, xb⟩ ⊢* ⟨Π, p, b⟩` "without changing the portion Π of the stack"
iff `a[x]b` is a chain with a support `q ↝ p`, where `a = symbol(Π)`.
To state and use this, runs have to be taken *relative to* `Π`.

DECISIONE 16 — "without changing Π" means "no move acts on Π".

A relative run is a run on a relative stack `S` that sits on a context
of which only the top symbol `a` is known. Push compares with `a` when
`S` is empty; shift and pop act on `S` only, so they are not available
at all when `S` is empty. The context is never read in any other way,
and never written. -/

/-- Top symbol of the relative stack `S` on a context whose top symbol is
`a`. `a = none` is `#`, i.e. an empty context. -/
def topSymbolAbove (a : Option α) : Stack α Q → Option α
  | [] => a  -- nothing above the context: its top symbol a
  | (b, _) :: _ => some b

/-- A move of `A` on a relative stack over a context with top symbol `a`
(paper, Def. I.2.1, moves; DECISIONE 16). Same three moves as `Step`,
except that push reads the context when the relative stack is empty. -/
inductive StepAbove (A : OPA α Q) (a : Option α) : Config α Q → Config α Q → Prop
  -- top ⋖ b  (top = a if the relative stack is empty):  ⟨S, p, bx⟩ ⊢ ⟨S[b,p], q, x⟩
  | push {S p q b x} :
      A.G.M (topSymbolAbove a S) (some b) = some .lt →
      A.push p b q →
      StepAbove A a ⟨S, p, b :: x⟩ ⟨(b, p) :: S, q, x⟩
  -- b ≐ c:  ⟨S[b,p], q, cx⟩ ⊢ ⟨S[c,p], r, x⟩   (only on the relative stack, never on the context)
  | shift {S p q r b c x} :
      A.G.M (some b) (some c) = some .eq →
      A.shift q c r →
      StepAbove A a ⟨(b, p) :: S, q, c :: x⟩ ⟨(c, p) :: S, r, x⟩
  -- b ⋗ next(w):  ⟨S[b,p], q, w⟩ ⊢ ⟨S, r, w⟩   (same)
  | pop {S p q r b w} :
      A.G.M (some b) (nextSymbol w) = some .gt →
      A.pop q p r →
      StepAbove A a ⟨(b, p) :: S, q, w⟩ ⟨S, r, w⟩

/-- Runs on a relative stack. -/
abbrev StepsAbove (A : OPA α Q) (a : Option α) : Config α Q → Config α Q → Prop :=
  Relation.ReflTransGen (StepAbove A a)

/-- The configuration `c` with its relative stack put on top of `B`. -/
-- ⟨S, q, w⟩  ↦  ⟨B·S, q, w⟩
def Config.lift (B : Stack α Q) (c : Config α Q) : Config α Q :=
  ⟨c.stack ++ B, c.state, c.input⟩

-- over the context #, the top is the ordinary one
@[simp] theorem topSymbolAbove_none (S : Stack α Q) :
    topSymbolAbove none S = topSymbol S := by
  -- S empty or not: in both cases the two sides are the same by definition
  cases S with
  | nil => rfl
  | cons x S => cases x; rfl

-- top of B·T over a  =  top of T over (top of B over a)
@[simp] theorem topSymbolAbove_append (a : Option α) (T B : Stack α Q) :
    topSymbolAbove a (T ++ B) = topSymbolAbove (topSymbolAbove a B) T := by
  -- T empty or not: in both cases the two sides are the same by definition
  cases T with
  | nil => rfl
  | cons x T => cases x; rfl

/-! ## Relative runs over `#` are the runs of the automaton -/

/-- Over an empty context (`#`), relative moves are exactly the moves of
`A`: `Step` is the special case of `StepAbove` with no stack below. -/
theorem stepAbove_none_iff {A : OPA α Q} {c c' : Config α Q} :
    StepAbove A none c c' ↔ Step A c c' := by
  constructor
  -- ⟹ : the same move; push reads the top of S over #, which is the top of S
  · intro h
    cases h with
    | push hM h => exact Step.push (by simpa using hM) h
    | shift hM h => exact Step.shift hM h
    | pop hM h => exact Step.pop hM h
  -- ⟸ : the same
  · intro h
    cases h with
    | push hM h => exact StepAbove.push (by simpa using hM) h
    | shift hM h => exact StepAbove.shift hM h
    | pop hM h => exact StepAbove.pop hM h

-- the same for runs:  c ⊢* c' over #   ⟺   c ⊢* c'
theorem stepsAbove_none_iff {A : OPA α Q} {c c' : Config α Q} :
    StepsAbove A none c c' ↔ Steps A c c' :=
  -- ⟹ , move by move
  ⟨fun h => Relation.ReflTransGen.mono (fun _ _ => stepAbove_none_iff.mp) _ _ h,
   -- ⟸ , move by move
   fun h => Relation.ReflTransGen.mono (fun _ _ => stepAbove_none_iff.mpr) _ _ h⟩

/-! ## Locality -/

/-- A relative move over the context `topSymbolAbove a B` is also a
relative move over `a` once the relative stack is put on top of `B`. -/
-- c ⊢ c' over top(B)   ⟹   B·c ⊢ B·c'
theorem StepAbove.lift {A : OPA α Q} {a : Option α} {B : Stack α Q}
    {c c' : Config α Q} (h : StepAbove A (topSymbolAbove a B) c c') :
    StepAbove A a (c.lift B) (c'.lift B) := by
  -- the same move with B below; only push reads the context, and the top it reads is the same
  cases h with
  | push hM h => exact StepAbove.push (by rwa [topSymbolAbove_append]) h
  | shift hM h => exact StepAbove.shift hM h
  | pop hM h => exact StepAbove.pop hM h

-- c ⊢* c' over top(B)   ⟹   B·c ⊢* B·c'
theorem StepsAbove.lift {A : OPA α Q} {a : Option α} {B : Stack α Q}
    {c c' : Config α Q} (h : StepsAbove A (topSymbolAbove a B) c c') :
    StepsAbove A a (c.lift B) (c'.lift B) :=
  Relation.ReflTransGen.lift (Config.lift B) (fun _ _ => StepAbove.lift) _ _ h  -- move by move

/-- **Locality principle** (paper:842-847). A relative run depends on the
stack below it only through that stack's top symbol: it can be put on top
of *any* stack `B` with that top symbol and it is a run of `A`, which
never touches `B`.

This is the lemma the paper uses without stating it whenever it glues the
supports of the sub-chains `x₀, …, xₙ` of a composed chain into the
support of the whole chain (Def. I.2.2, eq. I.2.2): the sub-run for `xᵢ`
happens on top of `[aᵢ, q'₀]` and on top of whatever lies below it. -/
-- ⟨S, q, w⟩ ⊢* ⟨S', q', w'⟩ over top(B)   ⟹   ⟨B·S, q, w⟩ ⊢* ⟨B·S', q', w'⟩
theorem Steps.of_stepsAbove {A : OPA α Q} {B : Stack α Q} {c c' : Config α Q}
    (h : StepsAbove A (topSymbol B) c c') : Steps A (c.lift B) (c'.lift B) := by
  rw [← topSymbolAbove_none] at h  -- write top(B) as the top of B over #
  exact stepsAbove_none_iff.mp (StepsAbove.lift h)  -- lift to B, over the empty context #

end OPL
