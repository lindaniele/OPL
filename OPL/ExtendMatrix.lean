/- ++
  OPL/ExtendMatrix.lean

  The "extended matrix normal form": Statement II.3.1 of the paper, which is
  in Part II but is stated and proved for finite words too (paper:3125-3128).

  Main result: `isOPL_of_sub`. Over a finite alphabet, an OPL over a matrix
  `Γ` is an OPL over every matrix that contains `Γ`.
-/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Basic.Finite.Prod
import OPL.Automaton

namespace OPL

variable {α Q : Type}

/-! ++ ## The extended automaton

DECISIONE 24 — the construction is not the paper's. Statement II.3.1 lets
the automaton *guess* the lookahead and keeps a lookback and a lookahead
letter in the state, `O(|Σ|²·s)` states. Here nothing is guessed. The state
keeps the symbol on top of the stack, so that push and shift can check
their cell in the smaller matrix `Γ`. A pop cannot check its own cell,
because the transition does not see the lookahead; so the popped symbol is
recorded as *pending*, and the next push or shift checks every pending
symbol against the letter it reads. At the end of the input nothing has to
be checked: `a ⋗ #` always holds.

The price is the number of states, `s·(|Σ|+1)·2^|Σ|` instead of
`O(|Σ|²·s)`; no bound is stated here. The gain is that both
directions are simulations with no choice to justify. Two side effects:
the construction never reads `M(#, #)`, while the paper's accepts nothing
when that cell is empty; and the equivalence
`accepts_extend` holds for any alphabet, finiteness being needed only for
the number of states. -/

/-- ++ State of the extended automaton: a state of `A`, the symbol on top of the
stack, and the symbols popped since the last letter was read. -/
-- s = (q, t, P):  q state of A,  t symbol on top,  P pending symbols
abbrev ExtState (α Q : Type) : Type := Q × Option α × Set α

/-- ++ `A`, an OPA over `A.G`, turned into an OPA over a larger matrix `Γ'` that
accepts the same words (Statement II.3.1, finite words; DECISIONE 24). -/
def extendOPA (Γ' : OPAlphabet α) (A : OPA α Q) : OPA α (ExtState α Q) where
  G := Γ'  -- M' ⊇ M
  I := {s | s.1 ∈ A.I ∧ s.2.1 = none ∧ s.2.2 = ∅}  -- I' = { (q, #, ∅) : q ∈ I }
  F := {s | s.1 ∈ A.F}  -- F' = { (q, t, P) : q ∈ F }
  -- (q, t, P) -b→ (q', b, ∅)   if  t ⋖ b in M,  c ⋗ b in M ∀ c ∈ P,  q' ∈ δ_push(q, b)
  push s b s' := A.G.M s.2.1 (some b) = some .lt ∧
    (∀ c ∈ s.2.2, A.G.M (some c) (some b) = some .gt) ∧
    A.push s.1 b s'.1 ∧ s'.2.1 = some b ∧ s'.2.2 = ∅
  -- the same, with  t ≐ b in M  and  q' ∈ δ_shift(q, b)
  shift s b s' := A.G.M s.2.1 (some b) = some .eq ∧
    (∀ c ∈ s.2.2, A.G.M (some c) (some b) = some .gt) ∧
    A.shift s.1 b s'.1 ∧ s'.2.1 = some b ∧ s'.2.2 = ∅
  -- pop of l = (p, u, _):  (q, c, P) ⟹ (q', u, P ∪ {c})   if  q' ∈ δ_pop(q, p)
  pop s l s' := A.pop s.1 l.1 s'.1 ∧ s'.2.1 = l.2.1 ∧
    ∃ c, s.2.1 = some c ∧ s'.2.2 = insert c s.2.2

/-- ++ The stack of the extended automaton over a stack of `A`: same symbols, and
each label records the symbol that was on top when it was pushed. -/
inductive StackExt : Stack α Q → Stack α (ExtState α Q) → Prop
  | nil : StackExt [] []
  -- [a,p] on S   ↦   [a,(p, top(S), P)] on S',  any P
  | cons {S S' a p P} : StackExt S S' →
      StackExt ((a, p) :: S) ((a, (p, topSymbol S, P)) :: S')

-- the two stacks have the same top symbol
theorem StackExt.top {S : Stack α Q} {S' : Stack α (ExtState α Q)} (h : StackExt S S') :
    topSymbol S' = topSymbol S := by
  cases h <;> rfl  -- both empty, or with the same letter on top

/-- ++ Forward: a move of `A` over its own matrix is a move of the extension. -/
-- c ⊢ d in A,  x ⋗ next ∀ x ∈ P   ⟹   c' ⊢ d' in the extension, and the pending
-- symbols of d' still take precedence over the next symbol
theorem extend_step {Γ' : OPAlphabet α} {A : OPA α Q} (hG : A.G.Sub Γ')
    {c d : Config α Q} (h : Step A c d) {S' : Stack α (ExtState α Q)} {P : Set α}
    (hS : StackExt c.stack S')
    (hP : ∀ x ∈ P, A.G.M (some x) (nextSymbol c.input) = some .gt) :
    ∃ (T' : Stack α (ExtState α Q)) (P' : Set α),
      Step (extendOPA Γ' A) ⟨S', (c.state, topSymbol c.stack, P), c.input⟩
        ⟨T', (d.state, topSymbol d.stack, P'), d.input⟩ ∧
      StackExt d.stack T' ∧ ∀ x ∈ P', A.G.M (some x) (nextSymbol d.input) = some .gt := by
  cases h with
  -- push: its cell is in M, and the pending symbols are checked and emptied
  | push hM hp =>
    -- cell in M ⊆ M';  conditions of push': t ⋖ a (hM), pending (hP), transition of A (hp)
    exact ⟨_, ∅, Step.push (by rw [hS.top]; exact hG _ _ _ hM) ⟨hM, hP, hp, rfl, rfl⟩,
      .cons hS, by simp⟩  -- the stacks still match;  no pending symbol is left
  -- shift: the same
  | shift hM hp =>
    cases hS with
    | cons hS' =>  -- the stack is not empty
      exact ⟨_, ∅, Step.shift (hG _ _ _ hM) ⟨hM, hP, hp, rfl, rfl⟩, .cons hS', by simp⟩
  -- pop of a: a becomes pending, and a ⋗ next since A pops
  | @pop S p q r a w hM hp =>
    cases hS with
    | cons hS' =>  -- the stack is not empty
      -- after the pop: the stacks match, pending P ∪ {a};  each has to be ⋗ next
      refine ⟨_, insert a P, Step.pop (hG _ _ _ hM) ⟨hp, rfl, a, rfl, rfl⟩, hS', ?_⟩
      intro x hx
      rcases hx with rfl | hx  -- x = a, or x ∈ P
      · exact hM  -- a ⋗ next, since A pops a
      · exact hP x hx  -- x ⋗ next, as before the pop

-- the same for runs:  c ⊢* d in A   ⟹   c' ⊢* d' in the extension
theorem extend_steps {Γ' : OPAlphabet α} {A : OPA α Q} (hG : A.G.Sub Γ')
    {c d : Config α Q} (h : Steps A c d) :
    ∀ {S' : Stack α (ExtState α Q)} {P : Set α}, StackExt c.stack S' →
      (∀ x ∈ P, A.G.M (some x) (nextSymbol c.input) = some .gt) →
      ∃ (T' : Stack α (ExtState α Q)) (P' : Set α),
        Steps (extendOPA Γ' A) ⟨S', (c.state, topSymbol c.stack, P), c.input⟩
          ⟨T', (d.state, topSymbol d.stack, P'), d.input⟩ ∧ StackExt d.stack T' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro S' P hS _; exact ⟨S', P, Relation.ReflTransGen.refl, hS⟩  -- no move
  | head h _ ih =>
    intro S' P hS hP
    obtain ⟨T', P', hstep, hS', hP'⟩ := extend_step hG h hS hP  -- the first move
    obtain ⟨T'', P'', hsteps, hS''⟩ := ih hS' hP'  -- the rest by induction
    exact ⟨T'', P'', Relation.ReflTransGen.head hstep hsteps, hS''⟩  -- join them

/-- ++ Backward: a run of the extension to a final configuration is a run of `A`,
and it certifies that the pending symbols take precedence over the next one. -/
-- c' ⊢* ⟨⊥, (qf, _, _), #⟩ in the extension
--   ⟹   x ⋗ next ∀ x ∈ P   and   c ⊢* ⟨⊥, qf, #⟩ in A
theorem unextend_steps {Γ' : OPAlphabet α} {A : OPA α Q} {sf : ExtState α Q}
    {c' : Config α (ExtState α Q)} (h : Steps (extendOPA Γ' A) c' ⟨[], sf, []⟩) :
    ∀ {S : Stack α Q}, StackExt S c'.stack → c'.state.2.1 = topSymbol S →
      (∀ x ∈ c'.state.2.2, A.G.M (some x) (nextSymbol c'.input) = some .gt) ∧
      Steps A ⟨S, c'.state.1, c'.input⟩ ⟨[], sf.1, []⟩ := by
  -- backward, from the last move to the first
  induction h using Relation.ReflTransGen.head_induction_on with
  -- at the end next = #, and x ⋗ # always
  | refl =>
    intro S hS _
    cases hS  -- the stack of A is empty too
    -- x ⋗ # for every x;  no move in A
    exact ⟨fun x _ => A.G.sharp_right x, Relation.ReflTransGen.refl⟩
  | head h _ ih =>
    intro S hS ht
    cases h with
    -- push: the transition itself says t ⋖ b and c ⋗ b ∀ c ∈ P
    | @push S' s s' a x _ htr =>
      -- hlt: t ⋖ a;  hpend: c ⋗ a ∀ c ∈ P;  hp: transition of A
      obtain ⟨hlt, hpend, hp, htop, -⟩ := htr
      obtain ⟨p, t, P⟩ := s  -- s = (p, t, P)
      simp only at ht hlt hpend hp
      subst ht  -- t is the top of S
      have := ih (S := (a, p) :: S) (.cons hS) htop  -- induction, after the push
      -- first claim: hpend;  second: push in A, then the rest
      exact ⟨hpend, Relation.ReflTransGen.head (Step.push hlt hp) this.2⟩
    -- shift: the same, with t ≐ b
    | @shift S' l s s' a b x _ htr =>
      -- heq: t ≐ b;  hpend: c ⋗ b ∀ c ∈ P;  hp: transition of A
      obtain ⟨heq, hpend, hp, htop, -⟩ := htr
      cases hS with
      | @cons S₀ _ _ p₀ P₀ hS' =>  -- the stack of A is S₀[a,p₀]
        have := ih (S := (b, p₀) :: S₀) (.cons hS') htop  -- induction, after the shift
        rw [ht] at heq  -- t is the top, a
        -- first claim: hpend;  second: shift in A, then the rest
        exact ⟨hpend, Relation.ReflTransGen.head (Step.shift heq hp) this.2⟩
    -- pop of a: a is pending afterwards, so by induction a ⋗ next: A can pop too
    | @pop S' l s s' a w _ htr =>
      -- hp:   q' ∈ δ_pop(q, p₀)
      -- htop: the new top is the one recorded in the popped label
      -- hc:   the top recorded in s is c;   hins: P' = P ∪ {c}
      obtain ⟨hp, htop, c, hc, hins⟩ := htr
      cases hS with
      | @cons S₀ _ _ p₀ P₀ hS' =>  -- the stack of A is S₀[a,p₀]
        -- induction, after the pop:  x ⋗ next ∀ x ∈ P',  and A accepts
        have := ih (S := S₀) hS' htop
        rw [ht] at hc  -- the recorded top is the real one, a
        cases hc  -- hence c = a
        -- first claim: P ⊆ P', so x ⋗ next ∀ x ∈ P
        refine ⟨fun x hx => this.1 x (hins ▸ Set.mem_insert_of_mem _ hx), ?_⟩
        -- second claim: a ∈ P', so a ⋗ next: A pops a, then the rest
        exact Relation.ReflTransGen.head
          (Step.pop (this.1 a (hins ▸ Set.mem_insert _ _)) hp) this.2

/-- ++ The extension accepts the same words, over the larger matrix. -/
-- L(A') = L(A),  A' the extension over M' ⊇ M
theorem accepts_extend {Γ' : OPAlphabet α} {A : OPA α Q} (hG : A.G.Sub Γ') (w : List α) :
    Accepts (extendOPA Γ' A) w ↔ Accepts A w := by
  constructor
  -- ⟹ : backward simulation
  · rintro ⟨si, sf, ⟨hi, ht, -⟩, hf, h⟩
    -- si.1 ∈ I and sf.1 ∈ F;  the run of A comes from the backward simulation
    exact ⟨si.1, sf.1, hi, hf, (unextend_steps h (S := []) .nil ht).2⟩
  -- ⟸ : forward simulation, starting with P = ∅
  · rintro ⟨qi, qf, hi, hf, h⟩
    -- run of the extension, from the empty stack with nothing pending
    obtain ⟨T', P', hsteps, hS⟩ :=
      extend_steps hG h (S' := []) (P := ∅) .nil (by simp)
    cases hS  -- the final stack is empty
    -- from (qi, #, ∅) ∈ I' to (qf, #, P') ∈ F'
    exact ⟨(qi, none, ∅), (qf, none, P'), ⟨hi, rfl, rfl⟩, hf, hsteps⟩

/-- ++ **Statement II.3.1**, for finite words (paper:3125-3128): an OPL over a
matrix is an OPL over any larger matrix. A finite alphabet is needed, for
the states of the extension to be finitely many; without it the statement
is false (`Counterexamples.no_finite_opa_diag`). -/
-- M ⊆ M',  L OPL over M   ⟹   L OPL over M'   (Σ finite)
theorem isOPL_of_sub [Finite α] {Γ Γ' : OPAlphabet α} (hsub : Γ.Sub Γ')
    {L : Language α} (h : IsOPL Γ L) : IsOPL Γ' L := by
  obtain ⟨Q, _, A, hG, hA⟩ := h  -- A over M with L(A) = L
  -- states Q × (Σ ∪ {#}) × 2^Σ, finitely many
  exact ⟨ExtState α Q, inferInstance, extendOPA Γ' A, rfl,
    -- w ∈ L  ⟺  A accepts w  ⟺  the extension accepts w
    fun w => (hA w).trans (accepts_extend (hG ▸ hsub) w).symm⟩

end OPL
