/-
  OPL/Complement.lean

  The complement of the language of a deterministic OPA, within the words
  compatible with its matrix (Statement I.1.1).

  Main result: `accepts_complOPA`. For a deterministic `A`, the automaton
  with final and non-final states exchanged accepts exactly the compatible
  words that `A` does not accept.

  Exchanging the final states is the classical construction, and for it to
  work the automaton has to have, on each word, exactly one run to the end.
  * At most one: the matrix decides the kind of each move, and the
    transitions of a deterministic automaton are single-valued
    (`Deterministic.step_unique`).
  * At least one: this holds on compatible words only. A deterministic
    automaton has every transition, so only the matrix can stop it, and on a
    compatible word it never does (`steps_of_compatible`, OPL/MaxLang.lean).
  On a word that is not compatible neither automaton has a run to the end,
  which is why the complement is relative to `maxLang`.
-/
import OPL.Determinization
import OPL.MaxLang

namespace OPL

variable {α Q : Type}

/-- `A` with final and non-final states exchanged. -/
-- A with final states Q ∖ F
def complOPA (A : OPA α Q) : OPA α Q :=
  { A with F := A.Fᶜ }  -- Fᶜ = Q ∖ F

/-- The moves do not depend on the final states. -/
-- c ⊢ d in the complement   ⟺   c ⊢ d in A
theorem step_complOPA {A : OPA α Q} {c d : Config α Q} :
    Step (complOPA A) c d ↔ Step A c d := by
  constructor
  -- ⟹ : the same move
  · intro h
    cases h with
    | push hM hp => exact Step.push hM hp
    | shift hM hs => exact Step.shift hM hs
    | pop hM hp => exact Step.pop hM hp
  -- ⟸ : the same move
  · intro h
    cases h with
    | push hM hp => exact Step.push hM hp
    | shift hM hs => exact Step.shift hM hs
    | pop hM hp => exact Step.pop hM hp

-- c ⊢* d in the complement   ⟺   c ⊢* d in A
theorem steps_complOPA {A : OPA α Q} {c d : Config α Q} :
    Steps (complOPA A) c d ↔ Steps A c d :=
  ⟨fun h => Relation.ReflTransGen.mono (fun _ _ => step_complOPA.mp) _ _ h,  -- ⟹ , move by move
   fun h => Relation.ReflTransGen.mono (fun _ _ => step_complOPA.mpr) _ _ h⟩  -- ⟸ , move by move

/-! +++++ ## A deterministic OPA has at most one run -/

/-- +++++ In a deterministic OPA a configuration has at most one successor: the
matrix decides whether the move is a push, a shift or a pop, and each
transition has one result. -/
-- c ⊢ d  and  c ⊢ d'   ⟹   d = d'
theorem Deterministic.step_unique {A : OPA α Q} (hA : Deterministic A) :
    Relator.RightUnique (Step A) := by
  intro c d d' h h'
  -- the cell is the same, so the move is of the same kind; then the transition is unique
  cases h with
  | push hM hp =>
    cases h' with  -- h is a push
    -- h' is a push too: δ_push gives one state
    | push _ hp' => rw [(hA.det_push _ _).unique hp hp']
    | shift hM' _ => cases hM.symm.trans hM'  -- h' is a shift: the cell would be ⋖ and ≐
    | pop hM' _ => cases hM.symm.trans hM'  -- h' is a pop: the cell would be ⋖ and ⋗
  -- shift and pop: as for push
  | shift hM hs =>
    cases h' with
    | push hM' _ => cases hM.symm.trans hM'
    | shift _ hs' => rw [(hA.det_shift _ _).unique hs hs']
    | pop hM' _ => cases hM.symm.trans hM'
  | pop hM hp =>
    cases h' with
    | push hM' _ => cases hM.symm.trans hM'
    | shift hM' _ => cases hM.symm.trans hM'
    | pop _ hp' => rw [(hA.det_pop _ _).unique hp hp']

/-- +++++ In a deterministic OPA, two runs from the same configuration to the end
of the input, with the stack emptied, end in the same state. -/
-- c ⊢* ⟨⊥, qf, #⟩  and  c ⊢* ⟨⊥, qf', #⟩   ⟹   qf = qf'
theorem Deterministic.steps_unique {A : OPA α Q} (hA : Deterministic A) {c : Config α Q}
    {qf qf' : Q} (h : Steps A c ⟨[], qf, []⟩) (h' : Steps A c ⟨[], qf', []⟩) : qf = qf' := by
  -- one run is the beginning of the other, and no move follows the end
  rcases Relation.ReflTransGen.total_of_right_unique hA.step_unique h h' with h₁ | h₁
  · cases steps_nil_nil h₁  -- the run that comes after the end has no moves: same state
    rfl
  · cases steps_nil_nil h₁
    rfl

/-- For a deterministic `A`, exchanging final and non-final states gives the
complement within the compatible words: `complOPA A` accepts `w` iff `w` is
compatible with the matrix and `A` does not accept it. -/
-- w ∈ L(complement)   ⟺   w compatible with M  and  w ∉ L(A)
theorem accepts_complOPA {A : OPA α Q} (hA : Deterministic A) (w : List α) :
    Accepts (complOPA A) w ↔ Compatible A.G w ∧ ¬ Accepts A w := by
  constructor
  -- ⟹ : the complement accepts w
  · intro h
    -- accepted ⟹ compatible;  A does not accept w is left
    refine ⟨compatible_of_accepts (A := complOPA A) h, ?_⟩
    obtain ⟨qi, qf, hi, hf, hrun⟩ := h  -- h: run from qi ∈ I to qf ∉ F
    rintro ⟨qi', qf', hi', hf', hrun'⟩  -- suppose A accepts w too: run from qi' ∈ I to qf' ∈ F
    obtain rfl := hA.init.unique hi hi'  -- one initial state: qi = qi'
    obtain rfl := hA.steps_unique (steps_complOPA.mp hrun) hrun'  -- one run: qf = qf'
    exact (Set.mem_compl_iff _ _).mp hf hf'  -- but qf ∉ F and qf ∈ F: contradiction
  -- ⟸ : w is compatible (hw) and A does not accept it (hn)
  · rintro ⟨hw, hn⟩
    obtain ⟨qi, hi⟩ := hA.init.exists  -- qi: the initial state
    -- A has every transition, and w is compatible: it reads w to the end, in some qf
    obtain ⟨qf, hrun⟩ := steps_of_compatible (fun p a => (hA.det_push p a).exists)
      (fun p a => (hA.det_shift p a).exists) (fun p r => (hA.det_pop p r).exists) hw qi
    -- qf ∉ F, otherwise A would accept w;  so the complement accepts it
    exact ⟨qi, qf, hi, (Set.mem_compl_iff _ _).mpr fun hf => hn ⟨qi, qf, hi, hf, hrun⟩,
      steps_complOPA.mpr hrun⟩

/-- Over a total matrix every word is compatible: both conditions of
Def. I.1.6 conclude that a cell is defined. -/
-- no empty cell   ⟹   every word is compatible
theorem compatible_of_total {G : OPAlphabet α} (ht : G.Total) (w : List α) :
    Compatible G w :=
  -- (i) and (ii) both ask for a cell to be defined
  ⟨fun _ _ _ => ht _ _, fun _ _ _ _ _ _ _ _ => ht _ _⟩

end OPL
