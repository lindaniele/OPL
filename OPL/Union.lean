/- ++
  OPL/Union.lean

  The disjoint union of two automata for the union (Statement I.1.1).

  Main result: `isOPL_union_same`. The union of two OPLs over the same
  matrix is an OPL over that matrix, for any alphabet.
-/
import Mathlib.Basic.Finite.Sum
import OPL.Product

namespace OPL

variable {α Q Q' Q₁ Q₂ : Type}

/-! ++ ## Maps of states that reflect the transitions

`Step.map` (OPL/Product.lean) carries a run along a map of states. Here is
the converse: if every transition out of an image state is the image of a
transition, a run that starts in the image stays there and comes from a run
of the source automaton. -/

/-- ++ A move from a mapped configuration is the image of a move, when the map
reflects the transitions and the matrix of the target is contained in the
one of the source. -/
-- M' ⊆ M,  every transition of A' out of f(p) is the image of one of A
--   ⟹   if  f(c) ⊢ d' in A'  then  d' = f(d)  and  c ⊢ d in A
theorem Step.unmap {A : OPA α Q} {A' : OPA α Q'} (f : Q → Q') (hG : A'.G.Sub A.G)
    (hpush : ∀ p a q', A'.push (f p) a q' → ∃ q, q' = f q ∧ A.push p a q)
    (hshift : ∀ p a q', A'.shift (f p) a q' → ∃ q, q' = f q ∧ A.shift p a q)
    (hpop : ∀ p r q', A'.pop (f p) (f r) q' → ∃ q, q' = f q ∧ A.pop p r q)
    {c : Config α Q} {d' : Config α Q'} (h : Step A' (c.map f) d') :
    ∃ d, d' = d.map f ∧ Step A c d := by
  obtain ⟨S, p, w⟩ := c  -- c = ⟨S, p, w⟩
  -- case by case on the stack and on the move: take the transition of A, make the same move
  cases S with
  | nil =>
    simp only [Config.map, List.map_nil] at h  -- empty stack: only a push is possible
    cases h with
    | push hM hp =>
      obtain ⟨q, rfl, hq⟩ := hpush _ _ _ hp  -- the transition comes from A:  q' = f(q)
      -- the same push in A;  its cell is in M' ⊆ M
      exact ⟨⟨[(_, p)], q, _⟩, rfl, Step.push (hG _ _ _ hM) hq⟩
  | cons x S =>
    obtain ⟨a, r⟩ := x  -- the top of the stack is [a,r]
    simp only [Config.map, List.map_cons] at h
    cases h with
    | push hM hp =>
      obtain ⟨q, rfl, hq⟩ := hpush _ _ _ hp  -- as above
      exact ⟨⟨(_, p) :: (a, r) :: S, q, _⟩, rfl, Step.push (hG _ _ _ hM) hq⟩
    | shift hM hp =>
      obtain ⟨q, rfl, hq⟩ := hshift _ _ _ hp  -- the transition comes from A:  q' = f(q)
      exact ⟨⟨(_, r) :: S, q, _⟩, rfl, Step.shift (hG _ _ _ hM) hq⟩  -- the same shift in A
    | pop hM hp =>
      obtain ⟨q, rfl, hq⟩ := hpop _ _ _ hp  -- the transition comes from A:  q' = f(q)
      exact ⟨⟨S, q, w⟩, rfl, Step.pop (hG _ _ _ hM) hq⟩  -- the same pop in A

-- the same for runs:  f(c) ⊢* d'   ⟹   d' = f(d)  and  c ⊢* d
theorem Steps.unmap {A : OPA α Q} {A' : OPA α Q'} (f : Q → Q') (hG : A'.G.Sub A.G)
    (hpush : ∀ p a q', A'.push (f p) a q' → ∃ q, q' = f q ∧ A.push p a q)
    (hshift : ∀ p a q', A'.shift (f p) a q' → ∃ q, q' = f q ∧ A.shift p a q)
    (hpop : ∀ p r q', A'.pop (f p) (f r) q' → ∃ q, q' = f q ∧ A.pop p r q)
    {c : Config α Q} {d' : Config α Q'} (h : Steps A' (c.map f) d') :
    ∃ d, d' = d.map f ∧ Steps A c d := by
  induction h with
  | refl => exact ⟨c, rfl, Relation.ReflTransGen.refl⟩  -- no move: d = c
  | tail _ hs ih =>
    obtain ⟨d, rfl, hd⟩ := ih  -- by induction, the run so far is the image of a run to d
    -- the last move is the image of a move d ⊢ e
    obtain ⟨e, rfl, he⟩ := Step.unmap f hG hpush hshift hpop hs
    exact ⟨e, rfl, hd.tail he⟩  -- join them

/-! ++ ## The disjoint union of two automata -/

/-- ++ The disjoint union of two OPAs over a given matrix `Γ`: the states of
both, and the transitions of each on its own states (Statement I.1.1,
union). A run never leaves the side it starts on, stack labels included:
push and shift keep the side of the current state, and a pop needs the
popped label on the same side. -/
def sumOPA (Γ : OPAlphabet α) (A₁ : OPA α Q₁) (A₂ : OPA α Q₂) : OPA α (Q₁ ⊕ Q₂) where
  G := Γ
  I := {s | match s with  -- I₁ ⊎ I₂
    | .inl q => q ∈ A₁.I
    | .inr q => q ∈ A₂.I}
  F := {s | match s with  -- F₁ ⊎ F₂
    | .inl q => q ∈ A₁.F
    | .inr q => q ∈ A₂.F}
  -- both states on the same side: the transitions of that side; otherwise none
  push p a q := match p, q with
    | .inl p, .inl q => A₁.push p a q
    | .inr p, .inr q => A₂.push p a q
    | _, _ => False
  shift p a q := match p, q with
    | .inl p, .inl q => A₁.shift p a q
    | .inr p, .inr q => A₂.shift p a q
    | _, _ => False
  -- the popped label has to be on the same side too
  pop p r q := match p, r, q with
    | .inl p, .inl r, .inl q => A₁.pop p r q
    | .inr p, .inr r, .inr q => A₂.pop p r q
    | _, _, _ => False

/-- ++ A run of the union from a state of `A₁` is a run of `A₁`. -/
-- c in Q₁:  c ⊢* d' in the sum   ⟹   d' in Q₁  and  c ⊢* d' in A₁
theorem steps_sum_inl {Γ : OPAlphabet α} {A₁ : OPA α Q₁} {A₂ : OPA α Q₂} (hG : A₁.G = Γ)
    {c : Config α Q₁} {d' : Config α (Q₁ ⊕ Q₂)}
    (h : Steps (sumOPA Γ A₁ A₂) (c.map Sum.inl) d') :
    ∃ d, d' = d.map Sum.inl ∧ Steps A₁ c d := by
  refine Steps.unmap (A := A₁) Sum.inl (fun a b r hr => by rw [hG]; exact hr) ?_ ?_ ?_ h
  -- push, shift, pop: the new state is on side 1 (case 1); side 2 is impossible (case 2)
  · rintro p a (q | q) hp
    · exact ⟨q, rfl, hp⟩  -- a transition of A₁
    · exact hp.elim  -- there is none from side 1 to side 2
  · rintro p a (q | q) hp
    · exact ⟨q, rfl, hp⟩
    · exact hp.elim
  · rintro p r (q | q) hp
    · exact ⟨q, rfl, hp⟩
    · exact hp.elim

/-- ++ A run of the union from a state of `A₂` is a run of `A₂`. -/
-- the same on side 2
theorem steps_sum_inr {Γ : OPAlphabet α} {A₁ : OPA α Q₁} {A₂ : OPA α Q₂} (hG : A₂.G = Γ)
    {c : Config α Q₂} {d' : Config α (Q₁ ⊕ Q₂)}
    (h : Steps (sumOPA Γ A₁ A₂) (c.map Sum.inr) d') :
    ∃ d, d' = d.map Sum.inr ∧ Steps A₂ c d := by
  -- as above, with the sides exchanged
  refine Steps.unmap (A := A₂) Sum.inr (fun a b r hr => by rw [hG]; exact hr) ?_ ?_ ?_ h
  · rintro p a (q | q) hp
    · exact hp.elim
    · exact ⟨q, rfl, hp⟩
  · rintro p a (q | q) hp
    · exact hp.elim
    · exact ⟨q, rfl, hp⟩
  · rintro p r (q | q) hp
    · exact hp.elim
    · exact ⟨q, rfl, hp⟩

/-- ++ Over a common matrix, the disjoint union accepts exactly the words that
one of the two automata accepts. -/
-- L(A₁ ⊎ A₂) = L(A₁) ∪ L(A₂),  over the same matrix
theorem accepts_sum {Γ : OPAlphabet α} {A₁ : OPA α Q₁} {A₂ : OPA α Q₂}
    (hG₁ : A₁.G = Γ) (hG₂ : A₂.G = Γ) (w : List α) :
    Accepts (sumOPA Γ A₁ A₂) w ↔ Accepts A₁ w ∨ Accepts A₂ w := by
  constructor
  -- ⟹ : the run stays on the side of its initial state
  · rintro ⟨qi | qi, qf, hi, hf, h⟩
    -- initial state on side 1: the run is the image of a run of A₁
    · obtain ⟨⟨S, q, x⟩, hd, hsteps⟩ := steps_sum_inl hG₁ (c := ⟨[], qi, w⟩) h
      -- and it ends, renamed, in ⟨⊥, qf, #⟩
      simp only [Config.map, Config.mk.injEq, List.nil_eq, List.map_eq_nil_iff] at hd
      obtain ⟨rfl, rfl, rfl⟩ := hd
      exact Or.inl ⟨qi, q, hi, hf, hsteps⟩  -- so A₁ accepts w
    -- initial state on side 2: the same with A₂
    · obtain ⟨⟨S, q, x⟩, hd, hsteps⟩ := steps_sum_inr hG₂ (c := ⟨[], qi, w⟩) h
      simp only [Config.map, Config.mk.injEq, List.nil_eq, List.map_eq_nil_iff] at hd
      obtain ⟨rfl, rfl, rfl⟩ := hd
      exact Or.inr ⟨qi, q, hi, hf, hsteps⟩
  -- ⟸ : a run of A₁, or of A₂, is a run of the sum
  · rintro (⟨qi, qf, hi, hf, h⟩ | ⟨qi, qf, hi, hf, h⟩)
    -- rename the states into side 1: matrix and transitions are preserved
    · exact ⟨.inl qi, .inl qf, hi, hf,
        Steps.map (A := A₁) (A' := sumOPA Γ A₁ A₂) Sum.inl (fun a b r hr => hG₁ ▸ hr)
          (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) h⟩
    -- the same into side 2
    · exact ⟨.inr qi, .inr qf, hi, hf,
        Steps.map (A := A₂) (A' := sumOPA Γ A₁ A₂) Sum.inr (fun a b r hr => hG₂ ▸ hr)
          (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) h⟩

/-- ++ The union of two OPLs over the same matrix is an OPL over that matrix.
No hypothesis on the alphabet: compare `opl_union`, for two different
matrices, which needs `[Finite α]`. -/
-- L₁, L₂ OPLs over M   ⟹   L₁ ∪ L₂ OPL over M
theorem isOPL_union_same {Γ : OPAlphabet α} {L₁ L₂ : Language α}
    (h₁ : IsOPL Γ L₁) (h₂ : IsOPL Γ L₂) : IsOPL Γ (L₁ + L₂) := by
  -- take A₁ with L(A₁) = L₁ and A₂ with L(A₂) = L₂, both over M
  obtain ⟨Q₁, _, A₁, hG₁, hA₁⟩ := h₁
  obtain ⟨Q₂, _, A₂, hG₂, hA₂⟩ := h₂
  -- the automaton is the sum, with states Q₁ ⊎ Q₂ (finite)
  exact ⟨Q₁ ⊕ Q₂, inferInstance, sumOPA Γ A₁ A₂, rfl, fun w => by
    -- w ∈ L₁ ∪ L₂  ⟺  A₁ or A₂ accepts w  ⟺  the sum accepts w
    rw [Language.mem_add, hA₁, hA₂, accepts_sum hG₁ hG₂]⟩

end OPL
