/- +++++
  OPL/MaxLang.lean

  On a compatible word a run is never stuck, and the language of all
  compatible words is an OPL.

  Statement I.1.1 speaks of "the OPL of all strings compatible with `M₁`"
  (paper:553-554). That this language is an OPL is a claim of its own, which
  the paper does not prove. Here it is: `isOPL_maxLang`.

  Main results.
  * `cell_isSome_of_compatible`: on a compatible word, in every configuration
    that an OPA reaches from the initial one, the cell of the top of the stack
    and the next symbol is defined.
  * `steps_of_compatible`: an OPA whose three transitions are total reads
    every compatible word to the end, from any state.
  * `accepts_univ_iff`: the universal automaton accepts exactly the
    compatible words.

  This is the converse of `compatible_of_accepts` (OPL/Forcing.lean), and it
  is proved in the opposite way. There a run is given and the definition of
  compatible word is checked on it. Here the run has to be built, and what
  keeps it going is Def. I.1.6 applied to the configuration reached so far,
  read through the invariant `RunInv` of OPL/RunSupport.lean.
-/
import OPL.Forcing

namespace OPL

variable {α Q : Type}

/-! +++++ ## The cell that the next move reads

`RunInv` describes a reachable configuration as a stack of open chains and,
above the top one, a completed sub-body `x` that closes on the lookahead.
With `a` on top of the stack and `b` next, the input read so far ends with
`a x`, so `a x b` is a factor of `#w#`. If `x` is empty, `a b` are two
consecutive letters: Def. I.1.6(i). Otherwise `x` has a chain support, whose
body is a skeleton with chains inside (`ChainSupport.skeleton`): this is the
premise of Def. I.1.6(ii). In both cases the definition gives `M(a, b) ≠ ∅`. -/

/-- +++++ The current backbone symbol of an open chain is the last letter read on
its backbone. -/
-- c β = γ c'
theorem Backbone.eq_append {A : OPA α Q} {d c q β c' r} (h : Backbone A d c q β c' r) :
    ∃ γ, c :: β = γ ++ [c'] := by
  -- induction on the backbone
  induction h with
  | nil => exact ⟨[], rfl⟩  -- nothing read on it: the letter is c itself
  | @cons c _ x _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨γ, hγ⟩ := ih  -- hγ: the rest of the backbone ends with the current symbol
    exact ⟨c :: x ++ γ, by simp [hγ]⟩  -- c and x come before it

/-- +++++ On a compatible word, in every configuration reached from the initial
one the cell `M(top, next)` is defined, for any OPA. So a run can stop only
for lack of a transition, never because of the matrix. -/
-- w compatible,  ⟨⊥, q₀, w⟩ ⊢* c   ⟹   M(top, next) ≠ ∅
theorem cell_isSome_of_compatible {A : OPA α Q} {q₀ : Q} {w : List α}
    (hw : Compatible A.G w) {c : Config α Q} (h : Steps A ⟨[], q₀, w⟩ c) :
    (A.G.M (topSymbol c.stack) (nextSymbol c.input)).isSome := by
  -- read c through the invariant: stack of open chains, then a reduced sub-body x
  obtain ⟨d, z, x, t, hv, hF, hR⟩ := RunInv.of_stepsAbove (stepsAbove_none_iff.mpr h)
  obtain ⟨S, q, i⟩ := c  -- c = ⟨S, q, i⟩
  dsimp only at hv hF hR ⊢
  -- empty stack: the cell is M(#, #) or M(#, b)
  cases S with
  | nil =>
    cases i with
    | nil => simp [topSymbol, nextSymbol, A.G.sharp_sharp]  -- M(#, #) = ≐
    | cons b y => simp [topSymbol, nextSymbol, A.G.sharp_left]  -- M(#, b) = ⋖
  -- top a: if nothing is left to read the cell is M(a, #)
  | cons s S =>
    obtain ⟨a, p⟩ := s
    cases i with
    | nil => simp [topSymbol, nextSymbol, A.G.sharp_right]  -- M(a, #) = ⋗
    | cons b y =>
      cases hF with
      -- the top frame: its part of the input is x₀ f β
      | @cons z₀ _ _ x₀ _ f _ β _ _ _ _ _ _ hB =>
        -- +++++ the input read to build the stack ends with the top symbol `a`
        obtain ⟨γ, hγ⟩ := hB.eq_append  -- hγ: f β = γ a
        have hz : z₀ ++ x₀ ++ f :: β = z₀ ++ x₀ ++ γ ++ [a] := by rw [hγ]; simp
        rw [hz] at hv  -- so w = … a x b y
        -- x is empty, or has a support, between a and b
        have hR' : ChainSubRun A d (some a) t x q (some b) := hR
        cases hR' with
        | empty =>
          -- +++++ nothing between `a` and `b`: two consecutive letters
          exact hw.1 a b ⟨z₀ ++ x₀ ++ γ, y, by rw [← hv]; simp⟩  -- Def. I.1.6(i): M(a, b) ≠ ∅
        | chain hch =>
          -- +++++ a chain between `a` and `b`: the premise of Def. I.1.6(ii)
          obtain ⟨as, xs, rfl, hlen, hsk, hsub⟩ := hch.skeleton  -- x = skeleton with chains inside
          exact hw.2 (some a) (some b) as xs  -- Def. I.1.6(ii): M(a, b) ≠ ∅
            ⟨none :: (z₀ ++ x₀ ++ γ).map some, y.map some ++ [none], by rw [← hv]; simp⟩
            hlen hsk hsub

/-! +++++ ## A total automaton reads a compatible word to the end -/

/-- +++++ An OPA in which every push, shift and pop transition is defined reads
every compatible word to the end, from any state: it reaches the empty
stack with no input left. The matrix never stops it
(`cell_isSome_of_compatible`) and the transitions never do; each move
decreases `2 · |input| + |stack|`. -/
-- w compatible, δ_push, δ_shift, δ_pop total   ⟹   ⟨⊥, qi, w⟩ ⊢* ⟨⊥, qf, #⟩  for some qf
theorem steps_of_compatible {A : OPA α Q} (hpush : ∀ p a, ∃ q, A.push p a q)
    (hshift : ∀ p a, ∃ q, A.shift p a q) (hpop : ∀ p r, ∃ q, A.pop p r q)
    {w : List α} (hw : Compatible A.G w) (qi : Q) :
    ∃ qf, Steps A ⟨[], qi, w⟩ ⟨[], qf, []⟩ := by
  -- from any reachable c, by induction on n = 2·|input| + |stack|
  have key : ∀ n (c : Config α Q), 2 * c.input.length + c.stack.length = n →
      Steps A ⟨[], qi, w⟩ c → ∃ qf, Steps A c ⟨[], qf, []⟩ := by
    intro n
    -- strong induction: ih holds for every smaller measure
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hn hc  -- hc: c is reachable;  hn: its measure is n
      have hcell := cell_isSome_of_compatible hw hc  -- hcell: M(top, next) ≠ ∅
      obtain ⟨S, q, i⟩ := c  -- c = ⟨S, q, i⟩
      dsimp only at hn hcell
      -- empty stack: at the end if no input, otherwise push (# ⋖ b)
      cases S with
      | nil =>
        cases i with
        | nil => exact ⟨q, Relation.ReflTransGen.refl⟩  -- already at the end
        | cons b y =>
          obtain ⟨q', hq'⟩ := hpush q b  -- a push transition exists
          have hstep : Step A ⟨[], q, b :: y⟩ ⟨[(b, q)], q', y⟩ :=
            Step.push (A.G.sharp_left b) hq'
          -- one letter less, one symbol more on the stack: the measure decreases by 1
          obtain ⟨qf, hf⟩ := ih _ (by simp at hn ⊢; omega) _ rfl (hc.tail hstep)
          exact ⟨qf, Relation.ReflTransGen.head hstep hf⟩  -- the push, then the rest
      -- top a: the cell M(a, next) is defined, and it says which move to make
      | cons s S =>
        obtain ⟨a, p⟩ := s
        -- the cell is empty, or holds a relation r
        rcases hM : A.G.M (some a) (nextSymbol i) with _ | r
        · simp [topSymbol, hM] at hcell  -- empty: excluded by hcell
        · cases r with
          -- ⋖ : push
          | lt =>
            cases i with
            -- impossible: a ⋗ #, so the cell is not ⋖
            | nil => simp [nextSymbol, A.G.sharp_right] at hM
            | cons b y =>
              obtain ⟨q', hq'⟩ := hpush q b  -- a push transition exists
              have hstep : Step A ⟨(a, p) :: S, q, b :: y⟩ ⟨(b, q) :: (a, p) :: S, q', y⟩ :=
                Step.push hM hq'
              -- measure: − 1
              obtain ⟨qf, hf⟩ := ih _ (by simp at hn ⊢; omega) _ rfl (hc.tail hstep)
              exact ⟨qf, Relation.ReflTransGen.head hstep hf⟩
          -- ≐ : shift
          | eq =>
            cases i with
            -- impossible: a ⋗ #, so the cell is not ≐
            | nil => simp [nextSymbol, A.G.sharp_right] at hM
            | cons b y =>
              obtain ⟨q', hq'⟩ := hshift q b  -- a shift transition exists
              have hstep : Step A ⟨(a, p) :: S, q, b :: y⟩ ⟨(b, p) :: S, q', y⟩ :=
                Step.shift hM hq'
              -- measure: − 2
              obtain ⟨qf, hf⟩ := ih _ (by simp at hn ⊢; omega) _ rfl (hc.tail hstep)
              exact ⟨qf, Relation.ReflTransGen.head hstep hf⟩
          -- ⋗ : pop
          | gt =>
            obtain ⟨q', hq'⟩ := hpop q p  -- a pop transition exists
            have hstep : Step A ⟨(a, p) :: S, q, i⟩ ⟨S, q', i⟩ := Step.pop hM hq'
            obtain ⟨qf, hf⟩ := ih _ (by simp at hn ⊢; omega) _ rfl (hc.tail hstep)  -- measure: − 1
            exact ⟨qf, Relation.ReflTransGen.head hstep hf⟩
  exact key _ _ rfl Relation.ReflTransGen.refl  -- apply it to the initial configuration

/-! +++++ ## The language of all compatible words -/

/-- +++++ The universal automaton accepts every compatible word. -/
-- w compatible   ⟹   w ∈ L(U)
theorem accepts_univ_of_compatible {G : OPAlphabet α} {w : List α} (hw : Compatible G w) :
    Accepts (univOPA G) w := by
  -- U has every transition, so it reads w to the end
  obtain ⟨qf, h⟩ := steps_of_compatible (A := univOPA G) (fun _ _ => ⟨(), trivial⟩)
    (fun _ _ => ⟨(), trivial⟩) (fun _ _ => ⟨(), trivial⟩) hw ()
  exact ⟨(), qf, Set.mem_univ _, Set.mem_univ _, h⟩  -- every state of U is initial and final

/-- +++++ The universal automaton accepts exactly the words compatible with its
matrix: the matrix alone recognizes its "universe" (paper:622-623). -/
-- w ∈ L(U)   ⟺   w compatible
theorem accepts_univ_iff {G : OPAlphabet α} {w : List α} :
    Accepts (univOPA G) w ↔ Compatible G w :=
  -- ⟹ : compatible_of_accepts;  ⟸ : the theorem above
  ⟨compatible_of_accepts, accepts_univ_of_compatible⟩

/-- +++++ The language of all words compatible with `M` is an OPL over `(Σ, M)`,
recognized with one state (Statement I.1.1, "the OPL of all strings
compatible with `M₁`"; paper:553-554). No hypothesis on the alphabet. -/
-- L^max(M) is an OPL over M, with one state
theorem isOPL_maxLang (G : OPAlphabet α) : IsOPL G (maxLang G) :=
  -- U has one state, hence finitely many
  ⟨Unit, inferInstance, univOPA G, rfl, fun _ => accepts_univ_iff.symm⟩

end OPL
