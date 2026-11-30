/- +++++
  OPL/DetUpper.lean

  A deterministic extension of the matrix, with exponentially many states.

  Main result: `det_extension_upper`. A deterministic OPA with `s` states
  over `M` has, over any `M′ ⊇ M`, an equivalent deterministic OPA with
  `s · (|Σ| + 1) · 2^|Σ| + 1` states.

  With `DetExtension.card_ge_of_det_ext` this settles the deterministic
  cost of Statement II.3.1 up to the constant in the exponent: `2^(|Σ|/2)`
  states are needed, `s · (|Σ| + 1) · 2^|Σ| + 1` suffice
  (`DetExtension.nest_det_bounds`).

  The automaton is `extendOPA` (OPL/ExtendMatrix.lean, DECISIONE 24), which
  does not guess the lookahead, plus one state. `extendOPA` applied to a
  deterministic automaton is not deterministic in the sense of Def. I.2.3:
  its transitions have at most one result, but they are partial. That is
  how it rejects: when the smaller matrix forbids a move, or a symbol popped
  earlier does not take precedence over the letter being read, there is no
  transition. A deterministic OPA must have every transition, so the missing
  ones are sent to a sink state (`sinkOPA`). The completion is general: it
  turns any OPA with single-valued transitions and one initial state into a
  deterministic one for the same language, with one more state.
-/
import Mathlib.Tactic.Ring
import OPL.DetExtension

namespace OPL

variable {α Q : Type}

/-! +++++ ## Completing a partial deterministic automaton -/

/-- +++++ One initial state, and transitions with at most one result: a
deterministic OPA whose transition functions may be partial. -/
structure PartialDet (A : OPA α Q) : Prop where
  init : ∃! q, q ∈ A.I  -- I = {q₀}
  push : ∀ p a q q', A.push p a q → A.push p a q' → q = q'  -- |δ_push(p, a)| ≤ 1
  shift : ∀ p a q q', A.shift p a q → A.shift p a q' → q = q'  -- |δ_shift(p, a)| ≤ 1
  pop : ∀ p r q q', A.pop p r q → A.pop p r q' → q = q'  -- |δ_pop(p, r)| ≤ 1

/-- +++++ `A` with a sink state `none`: a missing transition leads to the sink,
and the sink is never left. -/
-- Q' = Q ∪ {sink}
def sinkOPA (A : OPA α Q) : OPA α (Option Q) where
  G := A.G
  I := some '' A.I
  F := some '' A.F
  -- δ'_push(p, a) = δ_push(p, a) if nonempty, otherwise {sink};  δ'_push(sink, a) = {sink}
  push s a s' := (∃ p q, s = some p ∧ s' = some q ∧ A.push p a q) ∨
    (s' = none ∧ ∀ p, s = some p → ¬ ∃ q, A.push p a q)
  -- the same for shift
  shift s a s' := (∃ p q, s = some p ∧ s' = some q ∧ A.shift p a q) ∨
    (s' = none ∧ ∀ p, s = some p → ¬ ∃ q, A.shift p a q)
  -- the same for pop; sink also if the popped label is the sink
  pop s l s' := (∃ p r q, s = some p ∧ l = some r ∧ s' = some q ∧ A.pop p r q) ∨
    (s' = none ∧ ∀ p r, s = some p → l = some r → ¬ ∃ q, A.pop p r q)

/-- +++++ The completion of a partial deterministic OPA is deterministic
(Def. I.2.3). -/
-- A has |δ| ≤ 1 everywhere   ⟹   A with the sink is deterministic
theorem sinkOPA_deterministic {A : OPA α Q} (hA : PartialDet A) :
    Deterministic (sinkOPA A) where
  init := by
    obtain ⟨q₀, hq₀, huniq⟩ := hA.init  -- q₀: the only initial state of A
    refine ⟨some q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩  -- q₀ is initial;  uniqueness is left
    rintro _ ⟨q, hq, rfl⟩
    rw [huniq q hq]  -- any other one is equal to q₀
  det_push := by
    intro s a
    -- from the sink: only to the sink
    rcases s with _ | p
    -- the sink is a result;  uniqueness is left
    · refine ⟨none, Or.inr ⟨rfl, fun p hp => by cases hp⟩, ?_⟩
      rintro y (⟨p, q, hs, -, -⟩ | ⟨rfl, -⟩)  -- y: another result
      · cases hs  -- a state of A: impossible, we start from the sink
      · rfl  -- the sink
    -- from p with a transition: only to its result
    · by_cases h : ∃ q, A.push p a q
      · obtain ⟨q, hq⟩ := h  -- q: the result in A
        refine ⟨some q, Or.inl ⟨p, q, rfl, rfl, hq⟩, ?_⟩  -- q is a result;  uniqueness is left
        rintro y (⟨p', q', hs, rfl, hq'⟩ | ⟨rfl, hno⟩)  -- y: another result
        · cases hs
          rw [hA.push _ _ _ _ hq' hq]  -- in A: it is q, since |δ| ≤ 1
        · exact absurd ⟨q, hq⟩ (hno p rfl)  -- the sink: excluded, A has a transition
      -- from p without a transition: only to the sink
      · refine ⟨none, Or.inr ⟨rfl, fun p' hp' => by cases hp'; exact h⟩, ?_⟩
        rintro y (⟨p', q', hs, rfl, hq'⟩ | ⟨rfl, -⟩)  -- y: another result
        · cases hs
          exact absurd ⟨q', hq'⟩ h  -- in A: excluded, A has no transition
        · rfl  -- the sink
  -- as for push
  det_shift := by
    intro s a
    rcases s with _ | p
    · refine ⟨none, Or.inr ⟨rfl, fun p hp => by cases hp⟩, ?_⟩
      rintro y (⟨p, q, hs, -, -⟩ | ⟨rfl, -⟩)
      · cases hs
      · rfl
    · by_cases h : ∃ q, A.shift p a q
      · obtain ⟨q, hq⟩ := h
        refine ⟨some q, Or.inl ⟨p, q, rfl, rfl, hq⟩, ?_⟩
        rintro y (⟨p', q', hs, rfl, hq'⟩ | ⟨rfl, hno⟩)
        · cases hs
          rw [hA.shift _ _ _ _ hq' hq]
        · exact absurd ⟨q, hq⟩ (hno p rfl)
      · refine ⟨none, Or.inr ⟨rfl, fun p' hp' => by cases hp'; exact h⟩, ?_⟩
        rintro y (⟨p', q', hs, rfl, hq'⟩ | ⟨rfl, -⟩)
        · cases hs
          exact absurd ⟨q', hq'⟩ h
        · rfl
  det_pop := by
    intro s l
    -- pop: defined in A, only its result
    by_cases h : ∃ p r q, s = some p ∧ l = some r ∧ A.pop p r q
    · obtain ⟨p, r, q, rfl, rfl, hq⟩ := h  -- q: the result in A
      -- q is a result;  uniqueness is left
      refine ⟨some q, Or.inl ⟨p, r, q, rfl, rfl, rfl, hq⟩, ?_⟩
      rintro y (⟨p', r', q', hs, hl, rfl, hq'⟩ | ⟨rfl, hno⟩)  -- y: another result
      · cases hs
        cases hl
        rw [hA.pop _ _ _ _ hq' hq]  -- in A: it is q, since |δ| ≤ 1
      · exact absurd ⟨q, hq⟩ (hno p r rfl rfl)  -- the sink: excluded, A has a transition
    -- pop: not defined in A, only the sink
    · refine ⟨none, Or.inr ⟨rfl, fun p r hs hl hq => h ⟨p, r, hq.choose, hs, hl, hq.choose_spec⟩⟩,
        ?_⟩
      rintro y (⟨p', r', q', hs, hl, rfl, hq'⟩ | ⟨rfl, -⟩)  -- y: another result
      · exact absurd ⟨p', r', q', hs, hl, hq'⟩ h  -- in A: excluded, A has no transition
      · rfl  -- the sink

/-- +++++ The sink is never left. -/
-- c ⊢ d,  state of c = sink   ⟹   state of d = sink
theorem sink_step {A : OPA α Q} {c d : Config α (Option Q)} (h : Step (sinkOPA A) c d)
    (hc : c.state = none) : d.state = none := by
  cases h with
  | push _ hp =>
    -- the new state is a result in A, or the sink
    rcases hp with ⟨p, q, hs, -, -⟩ | ⟨rfl, -⟩
    · exact absurd (hc.symm.trans hs) (by simp)  -- in A: impossible, we start from the sink
    · rfl  -- the sink
  -- shift and pop: as for push
  | shift _ hs' =>
    rcases hs' with ⟨p, q, hs, -, -⟩ | ⟨rfl, -⟩
    · exact absurd (hc.symm.trans hs) (by simp)
    · rfl
  | pop _ hp =>
    rcases hp with ⟨p, r, q, hs, -, -, -⟩ | ⟨rfl, -⟩
    · exact absurd (hc.symm.trans hs) (by simp)
    · rfl

-- c ⊢* d,  state of c = sink   ⟹   state of d = sink
theorem sink_steps {A : OPA α Q} {c d : Config α (Option Q)} (h : Steps (sinkOPA A) c d)
    (hc : c.state = none) : d.state = none := by
  -- move by move
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact sink_step hs ih

/-- +++++ A move of the completion from a configuration of `A` is a move of `A`,
or it falls into the sink. -/
-- c ⊢ d with c in A   ⟹   c ⊢ d in A,  or the state of d is the sink
theorem step_sinkOPA {A : OPA α Q} {c : Config α Q} {d : Config α (Option Q)}
    (h : Step (sinkOPA A) (c.map some) d) :
    (∃ c', d = c'.map some ∧ Step A c c') ∨ d.state = none := by
  obtain ⟨S, p, w⟩ := c  -- c = ⟨S, p, w⟩
  cases S with
  | nil =>  -- empty stack: only a push is possible
    simp only [Config.map, List.map_nil] at h
    cases h with
    | push hM hp =>
      -- the new state is a result in A, or the sink
      rcases hp with ⟨p', q, hs, rfl, hq⟩ | ⟨rfl, -⟩
      · cases hs
        exact Or.inl ⟨⟨[(_, p)], q, _⟩, rfl, Step.push hM hq⟩  -- in A: it is a move of A
      · exact Or.inr rfl  -- the sink
  | cons x S =>
    obtain ⟨a, r⟩ := x  -- the top of the stack is [a,r]
    simp only [Config.map, List.map_cons] at h
    cases h with
    -- push, shift, pop: as above
    | push hM hp =>
      rcases hp with ⟨p', q, hs, rfl, hq⟩ | ⟨rfl, -⟩
      · cases hs
        exact Or.inl ⟨⟨(_, p) :: (a, r) :: S, q, _⟩, rfl, Step.push hM hq⟩
      · exact Or.inr rfl
    | shift hM hs' =>
      rcases hs' with ⟨p', q, hs, rfl, hq⟩ | ⟨rfl, -⟩
      · cases hs
        exact Or.inl ⟨⟨(_, r) :: S, q, _⟩, rfl, Step.shift hM hq⟩
      · exact Or.inr rfl
    | pop hM hp =>
      rcases hp with ⟨p', r', q, hs, hl, rfl, hq⟩ | ⟨rfl, -⟩
      · cases hs
        cases hl
        exact Or.inl ⟨⟨S, q, w⟩, rfl, Step.pop hM hq⟩
      · exact Or.inr rfl

/-- +++++ A run of the completion that ends outside the sink is a run of `A`. -/
-- c ⊢* ⟨⊥, qf, #⟩ with qf ≠ sink   ⟹   c ⊢* ⟨⊥, qf, #⟩ in A
theorem steps_of_sinkOPA {A : OPA α Q} {qf : Q} {e : Config α (Option Q)}
    (h : Steps (sinkOPA A) e ⟨[], some qf, []⟩) :
    ∀ c : Config α Q, c.map some = e → Steps A c ⟨[], qf, []⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rintro ⟨S, q, w⟩ hc  -- no move: c = ⟨⊥, qf, #⟩
    simp only [Config.map, Config.mk.injEq, List.map_eq_nil_iff, Option.some.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact Relation.ReflTransGen.refl  -- no move in A either
  | head hstep hrest ih =>
    rintro c rfl  -- c: the configuration of A, hstep: the first move
    -- each move is a move of A: from the sink the run could not end in qf
    rcases step_sinkOPA hstep with ⟨c', rfl, hc'⟩ | hnone
    -- in A: that move, then the rest by induction
    · exact Relation.ReflTransGen.head hc' (ih c' rfl)
    -- into the sink: the run would end there, not in qf
    · exact absurd (sink_steps hrest hnone) (by simp)

/-- +++++ The completion accepts the same words. -/
-- L(A with the sink) = L(A)
theorem accepts_sinkOPA {A : OPA α Q} (w : List α) : Accepts (sinkOPA A) w ↔ Accepts A w := by
  constructor
  -- ⟹ : the run ends in a state of F, hence outside the sink
  · rintro ⟨_, _, ⟨qi, hi, rfl⟩, ⟨qf, hf, rfl⟩, h⟩
    exact ⟨qi, qf, hi, hf, steps_of_sinkOPA h ⟨[], qi, w⟩ rfl⟩  -- its run is a run of A
  -- ⟸ : a run of A is a run of the completion
  · rintro ⟨qi, qf, hi, hf, h⟩
    -- the run of A, with each state p seen as a state of the completion
    exact ⟨some qi, some qf, ⟨qi, hi, rfl⟩, ⟨qf, hf, rfl⟩,
      Steps.map (A := A) (A' := sinkOPA A) some (fun _ _ _ h => h)
        (fun p _ q h => Or.inl ⟨p, q, rfl, rfl, h⟩) (fun p _ q h => Or.inl ⟨p, q, rfl, rfl, h⟩)
        (fun p r q h => Or.inl ⟨p, r, q, rfl, rfl, rfl, h⟩) h⟩

/-! +++++ ## The extension without guessing is deterministic, up to the sink -/

/-- +++++ `extendOPA` applied to a deterministic automaton has one initial state
and single-valued transitions: the state of `A`, the symbol on top of the
stack and the set of pending symbols are all determined. Its transitions are
partial, which is how it rejects. -/
-- A deterministic   ⟹   the extension has one initial state and |δ| ≤ 1
theorem extendOPA_partialDet (Γ' : OPAlphabet α) {A : OPA α Q} (hA : Deterministic A) :
    PartialDet (extendOPA Γ' A) where
  -- the only initial state is (q₀, #, ∅)
  init := by
    obtain ⟨q₀, hq₀, huniq⟩ := hA.init  -- q₀: the initial state of A
    refine ⟨(q₀, none, ∅), ⟨hq₀, rfl, rfl⟩, ?_⟩  -- (q₀, #, ∅) is initial;  uniqueness is left
    rintro s ⟨h₁, h₂, h₃⟩
    exact Prod.ext (huniq _ h₁) (Prod.ext h₂ h₃)  -- the three components are the same
  -- (q', b, ∅):  q' is unique, and so are b and ∅
  push := by
    rintro s b s' s'' ⟨-, -, hp, ht, hP⟩ ⟨-, -, hp', ht', hP'⟩  -- two results of the same push
    -- q' by determinism of A;  top b in both;  pending ∅ in both
    exact Prod.ext ((hA.det_push _ _).unique hp hp')
      (Prod.ext (ht.trans ht'.symm) (hP.trans hP'.symm))
  shift := by
    -- two results of the same shift: the same
    rintro s b s' s'' ⟨-, -, hp, ht, hP⟩ ⟨-, -, hp', ht', hP'⟩
    exact Prod.ext ((hA.det_shift _ _).unique hp hp')
      (Prod.ext (ht.trans ht'.symm) (hP.trans hP'.symm))
  -- (q', u, P ∪ {c}):  q' is unique, u is in the popped label, c is the top
  pop := by
    -- two results of the same pop
    rintro s l s' s'' ⟨hp, ht, c, hc, hins⟩ ⟨hp', ht', c', hc', hins'⟩
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')  -- the popped symbol is the same
    -- q' by determinism of A;  top u in both;  pending P ∪ {c} in both
    exact Prod.ext ((hA.det_pop _ _).unique hp hp')
      (Prod.ext (ht.trans ht'.symm) (hins.trans hins'.symm))

/-- +++++ **A deterministic extension of the matrix.** A deterministic OPA with
`s` states over `M` has, over any `M′ ⊇ M`, an equivalent deterministic OPA
with `s · (|Σ| + 1) · 2^|Σ| + 1` states. -/
-- A deterministic over M ⊆ M',  s states
--   ⟹   A' deterministic over M',  L(A') = L(A),  s·(|Σ|+1)·2^|Σ| + 1 states
theorem det_extension_upper [Fintype α] [Fintype Q] {Γ' : OPAlphabet α} (A : OPA α Q)
    (hsub : A.G.Sub Γ') (hA : Deterministic A) :
    ∃ (Q' : Type) (_ : Fintype Q') (A' : OPA α Q'), A'.G = Γ' ∧ Deterministic A' ∧
      (∀ w, Accepts A' w ↔ Accepts A w) ∧
      Fintype.card Q' = Fintype.card Q * (Fintype.card α + 1) * 2 ^ Fintype.card α + 1 := by
  -- A' = the extension of A, completed with the sink
  refine ⟨Option (ExtState α Q), inferInstance, sinkOPA (extendOPA Γ' A), rfl,
    sinkOPA_deterministic (extendOPA_partialDet Γ' hA),  -- it is deterministic
    -- w ∈ L(A')  ⟺  w ∈ L(extension)  ⟺  w ∈ L(A)
    fun w => (accepts_sinkOPA w).trans (accepts_extend hsub w), ?_⟩
  -- |Q × (Σ ∪ {#}) × 2^Σ ∪ {sink}|
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_set]
  ring

namespace DetExtension

/-- +++++ **The deterministic cost of extending the matrix, for the example.**
Over `M′`, the words compatible with `M` are recognized by a deterministic
OPA with `(2k + 1) · 2^(2k) + 1` states, and by none with fewer than `2^k`.
Over `M` one state is enough (`nest_one_state`). The alphabet has `2k`
letters: the cost is `2^Θ(|Σ|)`. -/
-- over M', for L^max(M):  (2k+1)·2^(2k) + 1 states are enough,  2^k are needed
theorem nest_det_bounds (k : ℕ) :
    (∃ (Q' : Type) (_ : Fintype Q') (A' : OPA (NSym k) Q'), A'.G = nestAlphExt k ∧
      Deterministic A' ∧ (∀ w, Accepts A' w ↔ Compatible (nestAlph k) w) ∧
      Fintype.card Q' = (k + k + 1) * 2 ^ (k + k) + 1) ∧
    ∀ (Q' : Type) [Fintype Q'] (A' : OPA (NSym k) Q'), A'.G = nestAlphExt k →
      Deterministic A' → (∀ w, Accepts A' w ↔ Compatible (nestAlph k) w) →
      2 ^ k ≤ Fintype.card Q' := by
  -- lower bound: card_ge_of_det_ext
  refine ⟨?_, fun Q' _ A' hG hA' hL => card_ge_of_det_ext A' hG hA' hL⟩
  -- upper bound, with s = 1
  obtain ⟨Q', inst, A', hG, hA', hL, hcard⟩ :=
    det_extension_upper (univOPA (nestAlph k)) (nestAlph_sub_ext k) (univOPA_deterministic _)
  -- w ∈ L(A')  ⟺  U accepts w  ⟺  w compatible with M
  refine ⟨Q', inst, A', hG, hA', fun w => (hL w).trans accepts_univ_iff, ?_⟩
  rw [hcard]
  simp  -- |Q| = 1 and |Σ| = 2k

end DetExtension

end OPL
