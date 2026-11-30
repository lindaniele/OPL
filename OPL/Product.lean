/- ++
  OPL/Product.lean

  The product construction for the intersection (Statement I.1.1).

  Main result: `isOPL_inter_meet`. The intersection of two OPLs with
  compatible matrices is an OPL over the intersection of the matrices,
  for any alphabet.
-/
import Mathlib.Basic.Finite.Prod
import OPL.Automaton

namespace OPL

variable {α Q Q' Q₁ Q₂ : Type}

/-! ++ ## The intersection of two matrices

DECISIONE 23 — the product automaton runs over the *intersection* of the
two matrices. With matrices valued in `Option Prec` (DECISIONE 2) the
intersection is always representable, unlike the union: a cell is defined
when both matrices define it with the same relation.

The product of `A₁` over `Γ₁` and `A₂` over `Γ₂` cannot simply be run over
`unionM Γ₁ Γ₂`. A word may run through the union using a cell that only `Γ₂`
has; the first component would then make transitions that `A₁` never makes
over its own matrix, and the product would accept words outside `L₁`. Over
`meetM Γ₁ Γ₂` every move of the product is a move of both automata. -/

/-- ++ `M₁ ∩ M₂`: the cells that both matrices define, with the same relation. -/
def meetM (Γ₁ Γ₂ : OPAlphabet α) : OPAlphabet α where
  -- (M₁ ∩ M₂)(a, b) = r  if M₁(a, b) = M₂(a, b) = r,  ∅ otherwise
  M a b := match Γ₁.M a b, Γ₂.M a b with
    | some r₁, some r₂ => if r₁ = r₂ then some r₁ else none
    | _, _ => none
  sharp_left a := by simp [Γ₁.sharp_left a, Γ₂.sharp_left a]
  sharp_right a := by simp [Γ₁.sharp_right a, Γ₂.sharp_right a]
  sharp_sharp := by simp [Γ₁.sharp_sharp, Γ₂.sharp_sharp]

-- (M₁ ∩ M₂)(a, b) = r   ⟺   M₁(a, b) = r  and  M₂(a, b) = r
theorem meetM_eq_some {Γ₁ Γ₂ : OPAlphabet α} {a b : Option α} {r : Prec} :
    (meetM Γ₁ Γ₂).M a b = some r ↔ Γ₁.M a b = some r ∧ Γ₂.M a b = some r := by
  -- cases:  M₁(a,b) = ∅;  M₂(a,b) = ∅;  both defined, equal or different
  rcases h₁ : Γ₁.M a b with _ | r₁
  · simp [meetM, h₁]
  · rcases h₂ : Γ₂.M a b with _ | r₂
    · simp [meetM, h₁, h₂]
    · by_cases h : r₁ = r₂
      · subst h; simp [meetM, h₁, h₂]
      · simp [meetM, h₁, h₂, h]
        rintro rfl rfl; exact h rfl  -- both equal to r: then r₁ = r₂, against h

/-! ++ ## Maps of states -/

/-- ++ Rename the states of a configuration. -/
-- f applied to every state:  ⟨[a₁,p₁]…[aₙ,pₙ], q, w⟩ ↦ ⟨[a₁,f p₁]…[aₙ,f pₙ], f q, w⟩
def Config.map (f : Q → Q') (c : Config α Q) : Config α Q' :=
  ⟨c.stack.map (fun x => (x.1, f x.2)), f c.state, c.input⟩

-- renaming the states does not change the top symbol
theorem topSymbol_map (f : Q → Q') (S : Stack α Q) :
    topSymbol (S.map (fun x => (x.1, f x.2))) = topSymbol S := by
  -- S empty or not: the symbols are not changed
  cases S with
  | nil => rfl
  | cons x S => cases x; rfl

/-- ++ A map of states that preserves the transitions, towards an automaton with a
larger matrix, maps runs to runs. -/
-- M ⊆ M',  f preserves δ_push, δ_shift, δ_pop:   c ⊢ d in A   ⟹   f(c) ⊢ f(d) in A'
theorem Step.map {A : OPA α Q} {A' : OPA α Q'} (f : Q → Q') (hG : A.G.Sub A'.G)
    (hpush : ∀ p a q, A.push p a q → A'.push (f p) a (f q))
    (hshift : ∀ p a q, A.shift p a q → A'.shift (f p) a (f q))
    (hpop : ∀ p r q, A.pop p r q → A'.pop (f p) (f r) (f q))
    {c d : Config α Q} (h : Step A c d) : Step A' (c.map f) (d.map f) := by
  -- same move, on the renamed configuration
  cases h with
  -- push: the top is the same, the cell is in M ⊆ M', the transition is mapped by hpush
  | push hM h => exact Step.push (by rw [topSymbol_map]; exact hG _ _ _ hM) (hpush _ _ _ h)
  -- shift and pop: the same
  | shift hM h => exact Step.shift (hG _ _ _ hM) (hshift _ _ _ h)
  | pop hM h => exact Step.pop (hG _ _ _ hM) (hpop _ _ _ h)

-- the same for runs:  c ⊢* d in A   ⟹   f(c) ⊢* f(d) in A'
theorem Steps.map {A : OPA α Q} {A' : OPA α Q'} (f : Q → Q') (hG : A.G.Sub A'.G)
    (hpush : ∀ p a q, A.push p a q → A'.push (f p) a (f q))
    (hshift : ∀ p a q, A.shift p a q → A'.shift (f p) a (f q))
    (hpop : ∀ p r q, A.pop p r q → A'.pop (f p) (f r) (f q))
    {c d : Config α Q} (h : Steps A c d) : Steps A' (c.map f) (d.map f) :=
  -- move by move
  Relation.ReflTransGen.lift (Config.map f) (fun _ _ => Step.map f hG hpush hshift hpop) _ _ h

/-! ++ ## The product automaton -/

/-- ++ The product of two OPAs over a given matrix `Γ`: pairs of states, and
each transition is a transition of both (Statement I.1.1, intersection). -/
def prodOPA (Γ : OPAlphabet α) (A₁ : OPA α Q₁) (A₂ : OPA α Q₂) : OPA α (Q₁ × Q₂) where
  G := Γ
  I := {q | q.1 ∈ A₁.I ∧ q.2 ∈ A₂.I}  -- I₁ × I₂
  F := {q | q.1 ∈ A₁.F ∧ q.2 ∈ A₂.F}  -- F₁ × F₂
  -- (q₁, q₂) ∈ δ((p₁, p₂), …)   ⟺   q₁ ∈ δ₁(p₁, …)  and  q₂ ∈ δ₂(p₂, …)
  push p a q := A₁.push p.1 a q.1 ∧ A₂.push p.2 a q.2
  shift p a q := A₁.shift p.1 a q.1 ∧ A₂.shift p.2 a q.2
  pop p r q := A₁.pop p.1 r.1 q.1 ∧ A₂.pop p.2 r.2 q.2

/-- ++ Two stacks with the same symbols, and the stack of the pairs of labels. -/
inductive StackZip : Stack α Q₁ → Stack α Q₂ → Stack α (Q₁ × Q₂) → Prop
  | nil : StackZip [] [] []
  -- [a,p₁] and [a,p₂]  ↦  [a,(p₁,p₂)]
  | cons {S₁ S₂ S a p₁ p₂} : StackZip S₁ S₂ S →
      StackZip ((a, p₁) :: S₁) ((a, p₂) :: S₂) ((a, (p₁, p₂)) :: S)

-- the three stacks have the same top symbol
theorem StackZip.top {S₁ : Stack α Q₁} {S₂ : Stack α Q₂} {S} (h : StackZip S₁ S₂ S) :
    topSymbol S₁ = topSymbol S ∧ topSymbol S₂ = topSymbol S := by
  -- the three stacks are empty together, or begin with the same letter
  cases h <;> exact ⟨rfl, rfl⟩

/-- ++ From an empty stack with no input, no move is possible. -/
-- ⟨⊥, q, #⟩ ⊢* c   ⟹   c = ⟨⊥, q, #⟩
theorem steps_nil_nil {A : OPA α Q} {q : Q} {c : Config α Q}
    (h : Steps A ⟨[], q, []⟩ c) : c = ⟨[], q, []⟩ := by
  -- either the run has no move, or it has a first move to some c'
  rcases h.cases_head with h | ⟨c', hc, -⟩
  · exact h.symm  -- no move: c is the start
  · cases hc  -- first move: none is possible, with no letter to read and nothing to pop

/-- ++ Two runs to the end on the same input, from stacks with the same
symbols, over compatible matrices, make the same moves and pair up into a
run of the product.

At each step both runs read the same cell `(top, next)`. Each matrix defines
it, since each run moves, and compatibility makes the two relations equal:
the kind of move is decided by the matrices, not by the automata. No
uniqueness of the chain structure is needed, only this step-by-step
determinism. -/
-- c₁ ⊢* ⟨⊥, f₁, #⟩ in A₁,  c₂ ⊢* ⟨⊥, f₂, #⟩ in A₂,  same input, stacks with the same symbols
--   ⟹   (c₁, c₂) ⊢* ⟨⊥, (f₁, f₂), #⟩ in the product
theorem prod_steps {Γ : OPAlphabet α} {A₁ : OPA α Q₁} {A₂ : OPA α Q₂}
    (hc : A₁.G.Compatible A₂.G)
    (hΓ : ∀ a b r, A₁.G.M a b = some r → A₂.G.M a b = some r → Γ.M a b = some r)
    {f₁ : Q₁} {f₂ : Q₂} {c₁ : Config α Q₁} (h₁ : Steps A₁ c₁ ⟨[], f₁, []⟩) :
    ∀ {S₂ : Stack α Q₂} {q₂ : Q₂} {S : Stack α (Q₁ × Q₂)},
      Steps A₂ ⟨S₂, q₂, c₁.input⟩ ⟨[], f₂, []⟩ → StackZip c₁.stack S₂ S →
      Steps (prodOPA Γ A₁ A₂) ⟨S, (c₁.state, q₂), c₁.input⟩ ⟨[], (f₁, f₂), []⟩ := by
  -- induction on the run of A₁, from its first move
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  -- no move left in A₁: none in A₂ either
  | refl =>
    intro S₂ q₂ S h₂ hz
    cases hz  -- hz: the stacks are all empty
    cases steps_nil_nil h₂  -- so the run of A₂ is already at its end:  q₂ = f₂
    exact Relation.ReflTransGen.refl  -- no move in the product
  | head h h₁ ih =>
    intro S₂ q₂ S h₂ hz  -- h₂: run of A₂ on the same input;  hz: the stacks match
    cases h with
    -- A₁ pushes, so the cell is ⋖ in M₁, hence in M₂: A₂ pushes too
    | push hM hp =>
      -- first move of A₂: there is one, because there is input left
      rcases h₂.cases_head with h | ⟨c₂, hs, h₂'⟩
      · cases h  -- no move: the input would be empty
      · cases hs with
        | push hM₂ hp₂ =>
          -- both push: the product pushes the pair, then the induction
          exact Relation.ReflTransGen.head
            (Step.push (hΓ _ _ _ (hz.top.1 ▸ hM) (hz.top.2 ▸ hM₂)) ⟨hp, hp₂⟩)
            (ih h₂' (.cons hz))
        -- A₂ shifts or pops: M₂ would have another relation in that cell
        | shift hM₂ _ =>
          cases hz with
          | cons hz' => exact absurd (hc _ _ _ _ hM hM₂) (by decide)
        | pop hM₂ _ =>
          cases hz with
          | cons hz' => exact absurd (hc _ _ _ _ hM hM₂) (by decide)
    -- A₁ shifts (≐): A₂ shifts too
    | shift hM hp =>
      cases hz with
      | cons hz' =>  -- the stacks are not empty
        -- first move of A₂: there is one, because the stack is not empty
        rcases h₂.cases_head with h | ⟨c₂, hs, h₂'⟩
        · cases h
        · cases hs with
          | push hM₂ _ => exact absurd (hc _ _ _ _ hM hM₂) (by decide)
          | shift hM₂ hp₂ =>
            -- both shift: the product shifts, then the induction
            exact Relation.ReflTransGen.head (Step.shift (hΓ _ _ _ hM hM₂) ⟨hp, hp₂⟩)
              (ih h₂' (.cons hz'))
          | pop hM₂ _ => exact absurd (hc _ _ _ _ hM hM₂) (by decide)
    -- A₁ pops (⋗): A₂ pops too
    | pop hM hp =>
      cases hz with
      | cons hz' =>
        -- first move of A₂, as above
        rcases h₂.cases_head with h | ⟨c₂, hs, h₂'⟩
        · cases h
        · cases hs with
          | push hM₂ _ => exact absurd (hc _ _ _ _ hM hM₂) (by decide)
          | shift hM₂ _ => exact absurd (hc _ _ _ _ hM hM₂) (by decide)
          | pop hM₂ hp₂ =>
            -- both pop: the product pops, then the induction
            exact Relation.ReflTransGen.head (Step.pop (hΓ _ _ _ hM hM₂) ⟨hp, hp₂⟩)
              (ih h₂' hz')

/-- ++ Over the intersection of the matrices, the product accepts exactly the
words that both automata accept. -/
-- L(A₁ × A₂) = L(A₁) ∩ L(A₂),  over M₁ ∩ M₂
theorem accepts_prod {Γ₁ Γ₂ : OPAlphabet α} (hc : Γ₁.Compatible Γ₂)
    {A₁ : OPA α Q₁} {A₂ : OPA α Q₂} (hG₁ : A₁.G = Γ₁) (hG₂ : A₂.G = Γ₂) (w : List α) :
    Accepts (prodOPA (meetM Γ₁ Γ₂) A₁ A₂) w ↔ Accepts A₁ w ∧ Accepts A₂ w := by
  subst hG₁ hG₂  -- M₁ and M₂ are the matrices of A₁ and A₂
  constructor
  -- ⟹ : project the run on each component
  · rintro ⟨qi, qf, hi, hf, h⟩  -- h: run of the product from qi ∈ I to qf ∈ F
    -- A₁ : the map (p₁, p₂) ↦ p₁ preserves matrix and transitions
    exact ⟨⟨qi.1, qf.1, hi.1, hf.1,
        Steps.map (A := prodOPA (meetM A₁.G A₂.G) A₁ A₂) (A' := A₁) Prod.fst
          (fun a b r hr => (meetM_eq_some.mp hr).1)
          (fun _ _ _ h => h.1) (fun _ _ _ h => h.1) (fun _ _ _ h => h.1) h⟩,
      -- A₂ : the same with (p₁, p₂) ↦ p₂
      ⟨qi.2, qf.2, hi.2, hf.2,
        Steps.map (A := prodOPA (meetM A₁.G A₂.G) A₁ A₂) (A' := A₂) Prod.snd
          (fun a b r hr => (meetM_eq_some.mp hr).2)
          (fun _ _ _ h => h.2) (fun _ _ _ h => h.2) (fun _ _ _ h => h.2) h⟩⟩
  -- ⟸ : pair the two runs
  · rintro ⟨⟨qi₁, qf₁, hi₁, hf₁, h₁⟩, ⟨qi₂, qf₂, hi₂, hf₂, h₂⟩⟩
    -- start and end in the pairs of states; the run is given by prod_steps
    exact ⟨(qi₁, qi₂), (qf₁, qf₂), ⟨hi₁, hi₂⟩, ⟨hf₁, hf₂⟩,
      prod_steps hc (fun a b r h h' => meetM_eq_some.mpr ⟨h, h'⟩) h₁ h₂ .nil⟩

/-- ++ The intersection of two OPLs with compatible matrices is an OPL over
the intersection of the matrices. No hypothesis on the alphabet: compare
`opl_inter`, over the union, which needs `[Finite α]`. -/
-- L₁ OPL over M₁, L₂ OPL over M₂, compatible   ⟹   L₁ ∩ L₂ OPL over M₁ ∩ M₂
theorem isOPL_inter_meet {Γ₁ Γ₂ : OPAlphabet α} (hc : Γ₁.Compatible Γ₂)
    {L₁ L₂ : Language α} (h₁ : IsOPL Γ₁ L₁) (h₂ : IsOPL Γ₂ L₂) :
    IsOPL (meetM Γ₁ Γ₂) (L₁ ⊓ L₂) := by
  -- take A₁ with L(A₁) = L₁ and A₂ with L(A₂) = L₂
  obtain ⟨Q₁, _, A₁, hG₁, hA₁⟩ := h₁
  obtain ⟨Q₂, _, A₂, hG₂, hA₂⟩ := h₂
  -- the product, with states Q₁ × Q₂ (finite)
  exact ⟨Q₁ × Q₂, inferInstance, prodOPA (meetM Γ₁ Γ₂) A₁ A₂, rfl, fun w => by
    -- w ∈ L₁ ∩ L₂  ⟺  A₁ and A₂ accept w  ⟺  the product accepts w
    rw [Language.mem_inf, hA₁, hA₂, accepts_prod hc hG₁ hG₂]⟩

end OPL
