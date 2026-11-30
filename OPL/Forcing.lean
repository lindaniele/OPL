/- +++++
  OPL/Forcing.lean

  The matrix forces the parse: a run that reaches acceptance, started on
  the body of a chain, has to reduce that body before anything else.

  Main results.
  * `forcing`: the forcing lemma. If `x` is the body of a chain in the
    context of the stack and of the lookahead (up to the outermost cell,
    DECISIONE 17), every run of any OPA from `⟨S, q, x ++ y⟩` to acceptance
    begins with a run over `x` that does not touch `S`.
  * `compatible_of_accepts`: an accepted word is compatible with the matrix
    (paper:622-623).

  `stepsAbove_iff_chainSupport` (OPL/RunSupport.lean) says which structure a
  run builds. This file is the converse view: the structure determines the
  run. The kind of each move is decided by the matrix, so a run of `A` can
  be compared, move by move, with the run of the automaton that has every
  transition (`univOPA`), whose runs are exactly the chain structures.
-/
import OPL.RunSupport
import OPL.Product

namespace OPL

variable {α Q : Type}

/-! +++++ ## The universal automaton

One state and every transition: what it does is decided by the matrix
alone. A chain support of `univOPA G` is a chain structure over `G` with no
automaton attached, so `∃ d, ChainSupport (univOPA G) d a () x () b` reads
"`x` is the body of a chain between `a` and `b`, up to the cell `M(a, b)`". -/

/-- +++++ The universal automaton over a matrix: one state, every transition. -/
-- Q = {()},  I = F = Q,  δ_push(q, a) = δ_shift(q, a) = δ_pop(q, p) = Q
def univOPA (Γ : OPAlphabet α) : OPA α Unit where
  G := Γ
  I := Set.univ
  F := Set.univ
  push _ _ _ := True
  shift _ _ _ := True
  pop _ _ _ := True

/-! +++++ ## Chains are chain supports of the universal automaton

The converse of `ChainSupport.skeleton` and `ChainSupport.toChainD`, for the
automaton that has every transition. Depth is not tracked: the sub-bodies
come with their own bounds, and the maximum is taken along the way. -/

-- depth ≤ d  and  d ≤ e   ⟹   depth ≤ e   (also for the inner part)
theorem ChainSupport.mono {A : OPA α Q} {d e a q x p b}
    (h : ChainSupport A d a q x p b) (hde : d ≤ e) : ChainSupport A e a q x p b := by
  -- induction on e ≥ d:  e = d, then one more each time
  induction hde with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem ChainInner.mono {A : OPA α Q} {d e c q xs cs r b}
    (h : ChainInner A d c q xs cs r b) (hde : d ≤ e) : ChainInner A e c q xs cs r b := by
  -- the same
  induction hde with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- +++++ A simple chain is a composed chain whose sub-bodies are all empty. -/
-- ε a₁ ε a₂ … aₙ ε = a₁ a₂ … aₙ
theorem weave_replicate_nil (as : List α) :
    weave (List.replicate (as.length + 1) []) as = as := by
  -- induction on the letters
  induction as with
  | nil => rfl
  | cons a as ih =>
    -- one more letter a: the first sub-body is empty, then a, then the rest
    show weave (List.replicate (as.length + 1 + 1) []) (a :: as) = a :: as
    rw [List.replicate_succ]
    simp only [weave, List.nil_append, ih]

-- a ≐-run from f begins with f
theorem EqRun.eq_cons {G : OPAlphabet α} {f l : α} {x : List α} (h : EqRun G f x l) :
    ∃ cs, x = f :: cs := by
  -- x has one letter, f, or more than one
  cases h with
  | single => exact ⟨[], rfl⟩
  | cons _ _ => exact ⟨_, rfl⟩

/-- +++++ A sub-body: empty, or with its chain support. -/
theorem chainSubRun_univ {G : OPAlphabet α} {a b : Option α} {x : List α}
    (h : x ≠ [] → ∃ d, ChainSupport (univOPA G) d a () x () b) :
    ∃ d, ChainSubRun (univOPA G) d a () x () b := by
  -- empty sub-body: nothing to do; otherwise use its support
  by_cases hx : x = []
  · subst hx
    exact ⟨0, .empty⟩  -- any depth will do
  · obtain ⟨d, hd⟩ := h hx
    exact ⟨d, .chain hd⟩  -- the depth of its support

/-- +++++ The inner part: a backbone `c ≐ … ≐ l ⋗ b` and, by position, sub-bodies
that are empty or have a chain support between their borders. -/
-- c ≐ … ≐ l ⋗ b,  each xᵢ empty or with a support   ⟹   support for x₁ a₂ … aₙ xₙ
theorem chainInner_univ {G : OPAlphabet α} {b : Option α} {cs : List α} {c l : α}
    {xs : List (List α)} (hrun : EqRun G c (c :: cs) l) (hgt : G.M (some l) b = some .gt)
    (hlen : xs.length = cs.length + 1)
    (hsub : ∀ i (h : i < xs.length), xs[i] ≠ [] →
      ∃ d, ChainSupport (univOPA G) d ((borders (some c) cs b).getD i none) () xs[i] ()
        ((borders (some c) cs b).getD (i + 1) none)) :
    ∃ d, ChainInner (univOPA G) d c () xs cs () b := by
  -- induction on the backbone c₂ … cₙ
  induction cs generalizing c xs with
  -- one backbone symbol: one sub-body, between c and b
  | nil =>
    obtain rfl : c = l := by cases hrun; rfl  -- the backbone is only c, so c = l
    cases xs with
    | nil => simp at hlen  -- impossible: there is at least one sub-body
    | cons x xs =>
      -- exactly one sub-body, x
      obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      -- x is empty, or hsub (index 0) gives its support
      obtain ⟨d, hd⟩ := chainSubRun_univ (G := G) (a := some c) (b := b) (x := x)
        (fun hne => by
          have h0 := hsub 0 (by simp) (by simpa using hne)
          simpa [borders] using h0)
      exact ⟨d, .last hd hgt⟩
  -- c ≐ c': the rest by induction, then the first sub-body, between c and c'
  | cons c' cs ih =>
    cases hrun with
    | cons heq hrun' =>  -- heq: c ≐ c';  hrun': the backbone from c'
      cases xs with
      | nil => simp at hlen  -- impossible: there is at least one sub-body
      | cons x xs =>
        -- the rest, from c': the indices are moved by one
        obtain ⟨d₁, hin⟩ := ih hrun' (by simpa using hlen)
          (fun i h hne => by
            have hi := hsub (i + 1) (by simpa using h) (by simpa using hne)
            simpa [borders] using hi)
        -- the first sub-body x, between c and c' (index 0)
        obtain ⟨d₀, hd⟩ := chainSubRun_univ (G := G) (a := some c) (b := some c') (x := x)
          (fun hne => by
            have h0 := hsub 0 (by simp) (by simpa using hne)
            simpa [borders] using h0)
        -- the larger of the two depths
        exact ⟨max d₀ d₁,
          .cons (hd.mono (le_max_left _ _)) heq trivial (hin.mono (le_max_right _ _))⟩

/-- +++++ The premise of Def. I.1.6(ii), with chain supports of the universal
automaton for the sub-bodies, gives a chain support of the universal
automaton for the whole body. -/
-- a₀ ⋖ a₁ ≐ … ≐ aₙ ⋗ b,  each xᵢ empty or with a support
--   ⟹   x₀ a₁ x₁ … aₙ xₙ has a support in the universal automaton
theorem chainSupport_univ {G : OPAlphabet α} {a₀ b : Option α} {as : List α}
    {xs : List (List α)} (hlen : xs.length = as.length + 1) (hsk : SimpleSkeleton G a₀ as b)
    (hsub : ∀ i (h : i < xs.length), xs[i] ≠ [] →
      ∃ d, ChainSupport (univOPA G) d ((borders a₀ as b).getD i none) () xs[i] ()
        ((borders a₀ as b).getD (i + 1) none)) :
    ∃ d, ChainSupport (univOPA G) d a₀ () (weave xs as) () b := by
  obtain ⟨f, l, hrun, hlt, hgt⟩ := hsk  -- hlt: a₀ ⋖ f;  hrun: f ≐ … ≐ l;  hgt: l ⋗ b
  obtain ⟨cs, rfl⟩ := hrun.eq_cons  -- as = f :: cs
  cases xs with
  | nil => simp at hlen  -- impossible: there is at least one sub-body
  | cons x₀ xs =>
    -- the inner part x₁ a₂ … aₙ xₙ
    obtain ⟨d₁, hin⟩ := chainInner_univ hrun hgt (by simpa using hlen)
      (fun i h hne => by
        have hi := hsub (i + 1) (by simpa using h) (by simpa using hne)
        simpa [borders] using hi)
    -- the first sub-body x₀
    obtain ⟨d₀, h₀⟩ := chainSubRun_univ (G := G) (a := a₀) (b := some f) (x := x₀)
      (fun hne => by
        have h0 := hsub 0 (by simp) (by simpa using hne)
        simpa [borders] using h0)
    -- push and pop of U are always there (trivial);  depth: the larger of the two, plus one
    exact ⟨max d₀ d₁ + 1,
      .intro (h₀.mono (le_max_left _ _)) hlt trivial (hin.mono (le_max_right _ _)) trivial⟩

/-- +++++ A chain (Def. I.1.4) is a chain support of the universal automaton. -/
-- a[x]b chain   ⟹   x has a support in the universal automaton
theorem ChainD.toUniv {G : OPAlphabet α} {d a x b} (h : ChainD G d a x b) :
    ∃ e, ChainSupport (univOPA G) e a () x () b := by
  induction h with
  -- simple chain: all the sub-bodies are empty
  | @simple _ _ x _ hs =>
    obtain ⟨f, l, hrun, hlt, hgt, -⟩ := hs  -- the skeleton of the chain, without M(a, b) ≠ ∅
    -- the condition on the nonempty sub-bodies is void
    have := chainSupport_univ (xs := List.replicate (x.length + 1) []) (by simp)
      ⟨f, l, hrun, hlt, hgt⟩ (fun i h hne => absurd (by simp) hne)
    rwa [weave_replicate_nil] at this  -- with empty sub-bodies, what is woven is x itself
  -- composed chain: the sub-bodies have a support by induction
  | composed hs hlen _ ih =>
    obtain ⟨f, l, hrun, hlt, hgt, -⟩ := hs  -- the skeleton again
    exact chainSupport_univ hlen ⟨f, l, hrun, hlt, hgt⟩ ih  -- ih: the sub-bodies have a support

/-! +++++ ## Following the universal automaton

`A` and `univOPA A.G` read the same cell at each step, and the cell decides
the kind of move. So where the universal automaton makes a move on the
relative stack, `A` makes the same kind of move on the same relative
stack. -/

/-- +++++ If the universal automaton has a move on the relative stack of `c`, a
move of `A` from `c` put on top of `S` is that same move: it does not act on
`S`, and it forgets to the move of the universal automaton. -/
-- U universal, over the same matrix:  U moves on the relative stack of c,  A moves from S·c
--   ⟹   A makes the same move, and S is not touched
theorem step_follow {A : OPA α Q} {S : Stack α Q} {c c₁ : Config α Q} {e : Config α Unit}
    (hu : StepAbove (univOPA A.G) (topSymbol S) (c.map fun _ => ()) e)
    (h : Step A (c.lift S) c₁) :
    ∃ c', c₁ = c'.lift S ∧ c'.map (fun _ => ()) = e ∧ StepAbove A (topSymbol S) c c' := by
  obtain ⟨T, q, i⟩ := c  -- c = ⟨T, q, i⟩
  cases T with
  -- empty relative stack: only a push, for both
  | nil =>
    simp only [Config.map, List.map_nil] at hu
    simp only [Config.lift, List.nil_append] at h
    cases hu with
    | push hM _ =>
      cases h with
      -- A pushes too: same cell hM, transition hp
      | push _ hp => exact ⟨⟨[(_, q)], _, _⟩, rfl, rfl, .push hM hp⟩
      -- A shifts or pops: the cell would hold two different relations
      | shift hM' _ => cases hM'.symm.trans hM
      | pop hM' _ => cases hM'.symm.trans hM
  -- nonempty relative stack: the cell decides, and it is the same cell for both
  | cons t T =>
    obtain ⟨b₀, p₀⟩ := t  -- the top of the relative stack is [b₀,p₀]
    simp only [Config.map, List.map_cons] at hu
    simp only [Config.lift, List.cons_append] at h
    cases hu with
    -- cell ⋖ : both push
    | push hM _ =>
      cases h with
      -- the same push, on top of [b₀,p₀]
      | push _ hp => exact ⟨⟨(_, q) :: (b₀, p₀) :: T, _, _⟩, rfl, rfl, .push hM hp⟩
      -- A shifts or pops: two relations in one cell
      | shift hM' _ => cases hM'.symm.trans hM
      | pop hM' _ => cases hM'.symm.trans hM
    -- cell ≐ : both shift
    | shift hM _ =>
      cases h with
      -- A pushes: two relations in one cell
      | push hM' _ => cases hM'.symm.trans hM
      | shift _ hs => exact ⟨⟨(_, p₀) :: T, _, _⟩, rfl, rfl, .shift hM hs⟩  -- A shifts too
      | pop hM' _ => cases hM'.symm.trans hM
    -- cell ⋗ : both pop
    | pop hM _ =>
      cases h with
      -- A pushes or shifts: two relations in one cell
      | push hM' _ => cases hM'.symm.trans hM
      | shift hM' _ => cases hM'.symm.trans hM
      | pop _ hp => exact ⟨⟨T, _, _⟩, rfl, rfl, .pop hM hp⟩  -- A pops too

/-- +++++ A run of `A` to acceptance follows any relative run of the universal
automaton from the same relative stack and input: it reaches the same
relative stack without acting on `S`, and goes on from there. -/
-- U: e ⊢* d over top(S),  A: S·c ⊢* accept,  c = e up to states
--   ⟹   A: S·c ⊢* S·c' ⊢* accept,  with c' = d up to states and S not touched
theorem StepsAbove.follow {A : OPA α Q} {S : Stack α Q} {qf : Q} {e d : Config α Unit}
    (hu : StepsAbove (univOPA A.G) (topSymbol S) e d) :
    ∀ {c : Config α Q}, c.map (fun _ => ()) = e → Steps A (c.lift S) ⟨[], qf, []⟩ →
      ∃ c', c'.map (fun _ => ()) = d ∧ StepsAbove A (topSymbol S) c c' ∧
        Steps A (c'.lift S) ⟨[], qf, []⟩ := by
  -- induction on the run of U
  induction hu using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro c hc h  -- hc: c is e without states;  h: A accepts from S·c
    exact ⟨c, hc, Relation.ReflTransGen.refl, h⟩  -- U makes no move: take c' = c
  | head hstep _ ih =>
    intro c hc h
    subst hc  -- e is c without states
    -- first move of A: none, or S·c ⊢ c₁
    rcases h.cases_head with heq | ⟨c₁, h₁, h₂⟩
    · -- +++++ an accepting configuration has no relative stack and no input: no move
      obtain ⟨T, q, i⟩ := c
      -- S·c would be the accepting configuration: S, T and i are empty
      simp only [Config.lift, Config.mk.injEq, List.append_eq_nil_iff] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := heq
      simp only [Config.map, List.map_nil] at hstep
      cases hstep  -- but there U has no move, while it makes one: contradiction
    -- one move by step_follow, the rest by induction
    · obtain ⟨c', rfl, rfl, hc'⟩ := step_follow hstep h₁
      -- hrel: the rest of the run over the relative stack;  hfin: A still accepts
      obtain ⟨c'', hd, hrel, hfin⟩ := ih rfl h₂
      exact ⟨c'', hd, Relation.ReflTransGen.head hc' hrel, hfin⟩  -- the first move, then the rest

/-! +++++ ## The forcing lemma -/

/-- +++++ **Forcing.** Let `x` be the body of a chain in the context of the top of
the stack `S`, with the first symbol of `y` as lookahead (up to the cell
`M(top, lookahead)`: a chain support of the universal automaton). Then every
run of an OPA `A` from `⟨S, q, x ++ y⟩` to acceptance begins by reducing
`x` without acting on `S`, and continues from `⟨S, p, y⟩`.

So "the chains fully determine the structure of the computation"
(paper:834): the states are chosen by the automaton, the moves by the
matrix. -/
-- top(S)[x]next(y) chain,  ⟨S, q, xy⟩ ⊢* accept
--   ⟹   ⟨S, q, xy⟩ ⊢* ⟨S, p, y⟩ ⊢* accept  for some p, the first part without touching S
theorem forcing {A : OPA α Q} {S : Stack α Q} {q qf : Q} {x y : List α}
    (hx : ∃ d, ChainSupport (univOPA A.G) d (topSymbol S) () x () (nextSymbol y))
    (h : Steps A ⟨S, q, x ++ y⟩ ⟨[], qf, []⟩) :
    ∃ p, StepsAbove A (topSymbol S) ⟨[], q, x ++ y⟩ ⟨[], p, y⟩ ∧
      Steps A ⟨S, p, y⟩ ⟨[], qf, []⟩ := by
  -- U has a run over x, since a support gives a run; A follows it
  obtain ⟨d, hd⟩ := hx  -- hd: x has a support of depth ≤ d in U
  -- hd.stepsAbove y: run of U  ⟨⊥, xy⟩ ⊢* ⟨⊥, y⟩;  `follow` makes A copy it, up to ⟨T, p, i⟩
  --   hmap: without states, ⟨T, p, i⟩ is the end of the run of U
  --   hrel: A gets there without touching S
  --   hfin: from there A still reaches acceptance
  obtain ⟨⟨T, p, i⟩, hmap, hrel, hfin⟩ :=
    StepsAbove.follow (S := S) (qf := qf) (hd.stepsAbove y rfl) (c := ⟨[], q, x ++ y⟩) rfl h
  -- U ends with empty relative stack and input y: so does A
  simp only [Config.map, Config.mk.injEq, List.map_eq_nil_iff] at hmap  -- T = ⊥ and i = y
  obtain ⟨rfl, -, rfl⟩ := hmap  -- replace T with ⊥ and i with y
  exact ⟨p, hrel, hfin⟩  -- p is the state we were looking for

/-- +++++ The run of `A` that the forcing lemma isolates is a chain support of `A`
itself, for the same chain. -/
-- the part over x is a support q ↝ p of A
theorem forcing_support {A : OPA α Q} {S : Stack α Q} {q qf : Q} {x y : List α} (hne : x ≠ [])
    (hx : ∃ d, ChainSupport (univOPA A.G) d (topSymbol S) () x () (nextSymbol y))
    (h : Steps A ⟨S, q, x ++ y⟩ ⟨[], qf, []⟩) :
    ∃ p d, ChainSupport A d (topSymbol S) q x p (nextSymbol y) ∧
      Steps A ⟨S, p, y⟩ ⟨[], qf, []⟩ := by
  -- forcing gives the run over x, and a run over x is a support
  obtain ⟨p, hrel, hfin⟩ := forcing hx h
  obtain ⟨d, hd⟩ := (stepsAbove_iff_chainSupport hne).mp hrel  -- a run over x ⟹ a support of x
  exact ⟨p, d, hd, hfin⟩

/-! +++++ ## Reading `#w#` along a run

`#w#` is the list `none :: (w.map some ++ [none])` (DECISIONE 18). From a
configuration, what is left of it is the symbol on top of the stack, the
input and the final `#`. -/

/-- +++++ A run to acceptance stops at every position of what is left of `#w#`:
for each symbol `a₀` that is not the last, it passes through a configuration
with `a₀` on top of the stack and the rest still to be read. -/
-- top · input · # = pre a₀ rest,  rest ≠ ε
--   ⟹   the run passes through a configuration with top a₀ and rest still to be read
theorem steps_through {A : OPA α Q} {qf : Q} {c : Config α Q}
    (h : Steps A c ⟨[], qf, []⟩) :
    ∀ {pre : List (Option α)} {a₀ : Option α} {rest : List (Option α)},
      topSymbol c.stack :: (c.input.map some ++ [none]) = pre ++ a₀ :: rest → rest ≠ [] →
      ∃ c', Steps A c c' ∧ Steps A c' ⟨[], qf, []⟩ ∧ topSymbol c'.stack = a₀ ∧
        c'.input.map some ++ [none] = rest := by
  -- induction on the run, from its first move
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro pre a₀ rest heq hne  -- heq: where a₀ is;  hne: something comes after it
    -- no move left: only # # remains, and a₀ is the first of the two
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq  -- a₀ is the first symbol, the top
      -- no move: we are already there
      exact ⟨_, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, heq.1, heq.2⟩
    | cons p pre =>
      -- a₀ would come later, and after it there would be nothing
      have := congrArg List.length heq
      simp at this
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne  -- against hne
  | head hstep hrest ih =>
    intro pre a₀ rest heq hne  -- heq: where a₀ is;  hne: something comes after it
    cases pre with
    -- a₀ is the current top: stop here
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq  -- a₀ is the first symbol, the top
      -- no move made; the whole run is still to come
      exact ⟨_, Relation.ReflTransGen.refl, Relation.ReflTransGen.head hstep hrest,
        heq.1, heq.2⟩
    -- a₀ is further on: make one move and use the induction
    | cons p pre =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨-, heq⟩ := heq  -- drop the first symbol, the current top
      cases hstep with
      -- push and shift: one symbol less to read
      | push hM hp =>
        -- induction: the letter just read is the new top
        obtain ⟨c', h₁, h₂, h₃, h₄⟩ := ih (pre := pre) (by simpa [topSymbol] using heq) hne
        -- the move, then the part given by the induction
        exact ⟨c', Relation.ReflTransGen.head (Step.push hM hp) h₁, h₂, h₃, h₄⟩
      | shift hM hs =>
        -- the same
        obtain ⟨c', h₁, h₂, h₃, h₄⟩ := ih (pre := pre) (by simpa [topSymbol] using heq) hne
        exact ⟨c', Relation.ReflTransGen.head (Step.shift hM hs) h₁, h₂, h₃, h₄⟩
      -- pop: the input is the same, the new top comes before it
      | @pop S _ _ _ _ _ hM hp =>
        -- induction, with the new top as one more symbol before a₀
        obtain ⟨c', h₁, h₂, h₃, h₄⟩ := ih (pre := topSymbol S :: pre) (a₀ := a₀)
          (rest := rest) (by simpa using heq) hne
        -- the move, then the part given by the induction
        exact ⟨c', Relation.ReflTransGen.head (Step.pop hM hp) h₁, h₂, h₃, h₄⟩

/-- +++++ If what is left to read begins with `x` followed by `b`, the input is
`x ++ y` and `b` is the first symbol of `y`, or `#` at the end. -/
-- i# = x b …   ⟹   i = xy  with  next(y) = b
theorem input_split {i x : List α} {b : Option α} {post : List (Option α)}
    (h : i.map some ++ [none] = x.map some ++ b :: post) :
    ∃ y, i = x ++ y ∧ nextSymbol y = b := by
  -- compare letter by letter: induction on x
  induction x generalizing i with
  | nil =>
    cases i with
    -- x = ε and no input: b = #
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at h
      exact ⟨[], rfl, h.1⟩
    -- x = ε and input c…: b = c
    | cons c i =>
      simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
        List.cons.injEq] at h
      exact ⟨c :: i, rfl, h.1⟩
  | cons c x ih =>
    cases i with
    | nil => simp at h  -- impossible: x has a letter and the input has none
    | cons c' i =>
      -- the first letters are the same
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨y, rfl, hy⟩ := ih h  -- the rest by induction
      exact ⟨y, rfl, hy⟩

/-- +++++ In a configuration from which acceptance is reached, the cell of the
top of the stack and the next symbol is defined: either a move follows, and
every move reads that cell, or the configuration is the accepting one, and
the cell is `M(#, #)`, which no move reads and the alphabet fixes
(DECISIONE 25). -/
-- c ⊢* accept   ⟹   M(top, next) ≠ ∅
theorem cell_isSome_of_steps {A : OPA α Q} {qf : Q} {c : Config α Q}
    (h : Steps A c ⟨[], qf, []⟩) :
    (A.G.M (topSymbol c.stack) (nextSymbol c.input)).isSome := by
  -- already at the end: the cell is M(#, #)
  rcases h.cases_head with rfl | ⟨c', hc, -⟩
  · simp [topSymbol, nextSymbol, A.G.sharp_sharp]  -- M(#, #) = ≐
  -- a move follows: each of the three reads that cell
  · cases hc with
    | push hM _ => simp [nextSymbol, hM]  -- M(top, next) = ⋖
    | shift hM _ => simp [topSymbol, nextSymbol, hM]  -- M(top, next) = ≐
    | pop hM _ => simp [topSymbol, hM]  -- M(top, next) = ⋗

/-! +++++ ## An accepted word is compatible -/

/-- +++++ An accepted word is compatible with the matrix of the automaton
(Def. I.1.6; paper:622-623).

(i) After a letter `c` is read it is on top of the stack with the next
letter `d` in the input, and acceptance is still to be reached.
(ii) When the left delimiter `a₀` of the factor is on top of the stack, the
run is forced through the body (`forcing`); then `a₀` is on top again with
the right delimiter `b` next. In both cases `cell_isSome_of_steps` applies.
The cell is `M(#, #)` exactly for the factor `#w#`, where no move follows. -/
-- w ∈ L(A)   ⟹   w compatible with M
theorem compatible_of_accepts {A : OPA α Q} {w : List α} (hw : Accepts A w) :
    Compatible A.G w := by
  obtain ⟨qi, qf, -, -, h⟩ := hw  -- h: accepting run on w
  refine ⟨?_, ?_⟩  -- the two conditions of Def. I.1.6
  -- (i) c, d consecutive in w: reach top = c with next = d, so M(c, d) ≠ ∅
  · rintro c d ⟨pre, post, rfl⟩
    -- the configuration with c on top and d next;  hc': from there the run still accepts
    obtain ⟨⟨S, q, i⟩, -, hc', htop, hin⟩ := steps_through h (pre := none :: pre.map some)
      (a₀ := some c) (rest := some d :: (post.map some ++ [none])) (by simp [topSymbol])
      (by simp)
    dsimp only at htop hin
    obtain ⟨y, rfl, hy⟩ := input_split (x := []) hin  -- next = d
    have := cell_isSome_of_steps hc'  -- so the cell read there is defined
    simpa [htop, hy] using this  -- and it is M(c, d)
  -- (ii) a₀ x b factor of #w#, x body of a chain: reach top = a₀ with x b … to be read
  · rintro a₀ b as xs ⟨pre, post, hfac⟩ hlen hsk hsub
    -- the configuration with a₀ on top and x b … to be read
    obtain ⟨⟨S, q, i⟩, -, hc', htop, hin⟩ := steps_through h (pre := pre) (a₀ := a₀)
      (rest := (weave xs as).map some ++ b :: post) (by simp [topSymbol, hfac]) (by simp)
    dsimp only at htop hin
    obtain ⟨y, rfl, hy⟩ := input_split hin  -- the input is x y, with next(y) = b
    subst htop hy  -- a₀ is the top, b is next(y)
    -- by forcing x is reduced: now top = a₀ and next = b, so M(a₀, b) ≠ ∅
    obtain ⟨p, -, hrest⟩ := forcing
      -- forcing needs a support of x in U: the skeleton, with a support for each sub-body
      (chainSupport_univ hlen hsk fun i hi hne => (hsub i hi hne).elim fun _ h => h.toUniv) hc'
    exact cell_isSome_of_steps hrest  -- the cell there is M(a₀, b)

end OPL
