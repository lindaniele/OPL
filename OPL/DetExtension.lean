/- +++++
  OPL/DetExtension.lean

  Extending the matrix of a deterministic OPA can cost exponentially many
  states in the size of the alphabet.

  Letters `a₁ … a_k`, `b₁ … b_k`. The matrix `M` (`nestAlph`) has `aᵢ ⋖ aⱼ`
  for `i < j` and `aᵢ ⋗ bⱼ` for `i ≠ j`; the matrix `M′` (`nestAlphExt`)
  adds the cells `aᵢ ⋗ bᵢ`. `L` is the set of the words compatible with `M`.

  Main results.
  * `nest_one_state`: over `M`, `L` is recognized by a deterministic OPA
    with one state.
  * `card_ge_of_det_ext`: every deterministic OPA over `M′` that recognizes
    `L` has at least `2 ^ k` states.
  * `card_ge_of_det_union`: the same for the union, in the form of
    Statement I.1.1: with `L₂` the words compatible with the matrix of the
    new cells alone, every deterministic OPA for `L ∪ L₂` over a matrix
    contained in the union of the two has at least `2 ^ k - k` states. Both
    operands are recognized with one state.

  Why. For `S = {i₁ < … < i_m}` take the word `a_{i₁} … a_{i_m} bⱼ`. Over `M`
  it is rejected when `j ∈ S`, *by the matrix*: when `aⱼ` comes to the top
  of the stack with `bⱼ` next, the cell is empty. Over `M′` the cell is
  there, and telling `j ∈ S` is left to the states. The automaton pushes the
  `a`'s and pops them all before reading `bⱼ`; **a pop transition does not
  see the lookahead**, so the state reached with the stack empty again
  depends on `S` only, and it must still decide, for every `j`, whether
  `j ∈ S`. A deterministic automaton therefore needs a state for every `S`.

  A nondeterministic automaton can guess `j` beforehand, which is what the
  construction of Statement II.3.1 does with a polynomial number of states;
  that is not formalized here. The result depends on the model: in an
  automaton whose pop transition reads the lookahead the argument does not
  apply.
-/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import OPL.Statements
import OPL.MaxLang

namespace OPL

variable {α Q : Type}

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

/-- +++++ The universal automaton is deterministic. -/
theorem univOPA_deterministic (Γ : OPAlphabet α) : Deterministic (univOPA Γ) where
  init := ⟨(), Set.mem_univ _, fun _ _ => rfl⟩  -- one state
  -- one result, and the transition is there (trivial)
  det_push := fun _ _ => ⟨(), trivial, fun _ _ => rfl⟩
  det_shift := fun _ _ => ⟨(), trivial, fun _ _ => rfl⟩
  det_pop := fun _ _ => ⟨(), trivial, fun _ _ => rfl⟩

namespace DetExtension

variable {k : ℕ}

/-- +++++ The letters: `inl i` is `aᵢ`, `inr j` is `bⱼ`. -/
abbrev NSym (k : ℕ) : Type := Fin k ⊕ Fin k

/-- +++++ `M`: `aᵢ ⋖ aⱼ` for `i < j`, `aᵢ ⋗ bⱼ` for `i ≠ j`. -/
def nestAlph (k : ℕ) : OPAlphabet (NSym k) where
  M
    | none, none => some .eq  -- # ≐ #
    | none, some _ => some .lt  -- # ⋖ a
    | some _, none => some .gt  -- a ⋗ #
    | some (.inl i), some (.inl j) => if i < j then some .lt else none  -- aᵢ ⋖ aⱼ  if i < j
    -- aᵢ ⋗ bⱼ  if i ≠ j;  M(aᵢ, bᵢ) = ∅
    | some (.inl i), some (.inr j) => if i = j then none else some .gt
    | some (.inr _), some _ => none  -- M(bᵢ, _) = ∅
  sharp_left _ := rfl
  sharp_right _ := rfl
  sharp_sharp := rfl

/-- +++++ `M′`: `M` with the cells `aᵢ ⋗ bᵢ` added. -/
def nestAlphExt (k : ℕ) : OPAlphabet (NSym k) where
  M
    | none, none => some .eq  -- # ≐ #
    | none, some _ => some .lt  -- # ⋖ a
    | some _, none => some .gt  -- a ⋗ #
    | some (.inl i), some (.inl j) => if i < j then some .lt else none  -- aᵢ ⋖ aⱼ  if i < j
    | some (.inl _), some (.inr _) => some .gt  -- aᵢ ⋗ bⱼ  for all i, j
    | some (.inr _), some _ => none  -- M(bᵢ, _) = ∅
  sharp_left _ := rfl
  sharp_right _ := rfl
  sharp_sharp := rfl

-- M ⊆ M'
theorem nestAlph_sub_ext (k : ℕ) : (nestAlph k).Sub (nestAlphExt k) := by
  intro a b r h
  -- compare the two matrices cell by cell:  #, aᵢ, bᵢ on each side
  rcases a with _ | (i | i) <;> rcases b with _ | (j | j) <;>
    simp_all [nestAlph, nestAlphExt]

/-- +++++ The indices of `S` in increasing order: `x_S` is this list of `a`'s. -/
-- S = {i₁ < … < i_m}  ↦  x_S = a_{i₁} … a_{i_m}
def nestWord (S : Finset (Fin k)) : List (Fin k) :=
  (List.finRange k).filter (· ∈ S)

-- the indices are strictly increasing
theorem nestWord_pairwise (S : Finset (Fin k)) : (nestWord S).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange k).filter _  -- part of an increasing list

-- aᵢ occurs in x_S   ⟺   i ∈ S
theorem mem_nestWord {S : Finset (Fin k)} {i : Fin k} : i ∈ nestWord S ↔ i ∈ S := by
  simp [nestWord]

/-! +++++ ## The run on `a_{i₁} … a_{i_m} bⱼ`

Three phases, for any OPA that has every push and pop transition, over any
matrix with the cells that the phase reads. -/

/-- +++++ The `a`'s of an increasing list are pushed one on top of the other. The
stack and the state reached do not depend on the rest of the input. -/
-- ⟨T, q, a_{i₁} … a_{i_m} y⟩ ⊢* ⟨T[a_{i₁},_] … [a_{i_m},_], q', y⟩,  q' the same for all y
theorem push_phase {B : OPA (NSym k) Q} (hpush : ∀ p a, ∃ q, B.push p a q)
    (hlt : ∀ i j : Fin k, i < j → B.G.M (some (.inl i)) (some (.inl j)) = some .lt) :
    ∀ l : List (Fin k), l.Pairwise (· < ·) → ∀ (T : Stack (NSym k) Q) (q : Q),
      (∀ a ∈ l.head?, B.G.M (topSymbol T) (some (.inl a)) = some .lt) →
      ∃ (T' : Stack (NSym k) Q) (q' : Q), T'.map Prod.fst = (l.map Sum.inl).reverse ∧
        ∀ y, Steps B ⟨T, q, l.map Sum.inl ++ y⟩ ⟨T' ++ T, q', y⟩ := by
  intro l
  -- induction on the list
  induction l with
  -- nothing to push
  | nil => intro _ T q _; exact ⟨[], q, rfl, fun _ => Relation.ReflTransGen.refl⟩
  | cons a l ih =>
    intro hl T q hT
    -- push the first letter, then the rest by induction
    obtain ⟨q₁, hq₁⟩ := hpush q (.inl a)
    -- the rest, from the stack T[a,q]:  hrun is its run, for every y
    obtain ⟨T', q', hT', hrun⟩ := ih (List.Pairwise.of_cons hl) ((.inl a, q) :: T) q₁
      -- the next letter has a larger index, so a ⋖ it
      (fun b hb => hlt a b (List.rel_of_pairwise_cons hl (List.mem_of_mem_head? hb)))
    -- the stack is the rest above [a,q]
    refine ⟨T' ++ [(.inl a, q)], q', by simp [hT'], fun y => ?_⟩
    -- the push of the first letter
    have hstep : Step B ⟨T, q, .inl a :: (l.map Sum.inl ++ y)⟩
        ⟨(.inl a, q) :: T, q₁, l.map Sum.inl ++ y⟩ := Step.push (hT a (by simp)) hq₁
    simpa using Relation.ReflTransGen.head hstep (hrun y)  -- the first push, then the rest

/-- +++++ Symbols that all take precedence over the next symbol are popped one
after the other. The state reached is fixed *before* the input is given: a
pop transition does not see the lookahead. -/
-- ⟨T·T', q, y⟩ ⊢* ⟨T, q', y⟩  if every symbol of T' is ⋗ next(y),  q' the same for all y
theorem pop_phase {B : OPA (NSym k) Q} (hpop : ∀ p r, ∃ q, B.pop p r q) :
    ∀ (T' T : Stack (NSym k) Q) (q : Q), ∃ q', ∀ y,
      (∀ x ∈ T', B.G.M (some x.1) (nextSymbol y) = some .gt) →
      Steps B ⟨T' ++ T, q, y⟩ ⟨T, q', y⟩ := by
  intro T'
  -- induction on the symbols to pop
  induction T' with
  | nil => intro T q; exact ⟨q, fun _ _ => Relation.ReflTransGen.refl⟩  -- nothing to pop
  | cons x T' ih =>
    intro T q
    obtain ⟨a, p⟩ := x  -- the top is [a,p]
    -- pop the first symbol, then the rest by induction
    obtain ⟨q₁, hq₁⟩ := hpop q p
    obtain ⟨q', hrun⟩ := ih T q₁  -- hrun: pops of the rest
    refine ⟨q', fun y hy => ?_⟩  -- q' is fixed here, before y is given
    -- the pop of a, since a ⋗ next(y)
    have hstep : Step B ⟨(a, p) :: (T' ++ T), q, y⟩ ⟨T' ++ T, q₁, y⟩ :=
      Step.pop (hy (a, p) (by simp)) hq₁
    -- the first pop, then the rest
    exact Relation.ReflTransGen.head hstep (hrun y fun x hx => hy x (by simp [hx]))

/-- +++++ From the empty stack, the last letter is pushed and popped. -/
-- ⟨⊥, t, b⟩ ⊢* ⟨⊥, f, #⟩
theorem last_phase {B : OPA (NSym k) Q} (hpush : ∀ p a, ∃ q, B.push p a q)
    (hpop : ∀ p r, ∃ q, B.pop p r q) (t : Q) (b : NSym k) :
    ∃ f, Steps B ⟨[], t, [b]⟩ ⟨[], f, []⟩ := by
  obtain ⟨u, hu⟩ := hpush t b  -- push b, from t to u
  obtain ⟨f, hf⟩ := hpop u t  -- pop it, label t, from u to f
  -- # ⋖ b: push;  b ⋗ #: pop
  exact ⟨f, Relation.ReflTransGen.head (Step.push (B.G.sharp_left b) hu)
    (Relation.ReflTransGen.head (Step.pop (B.G.sharp_right b) hf) Relation.ReflTransGen.refl)⟩

/-- +++++ The `a`'s of an increasing list are pushed and then popped, when each
takes precedence over `bⱼ`; the state `t` reached with the stack empty again
is the same for every `j`. -/
-- ⟨⊥, q₀, x_l bⱼ⟩ ⊢* ⟨⊥, t, bⱼ⟩,  t the same for all j with aᵢ ⋗ bⱼ ∀ i ∈ l
theorem prefix_run {B : OPA (NSym k) Q} (hpush : ∀ p a, ∃ q, B.push p a q)
    (hpop : ∀ p r, ∃ q, B.pop p r q)
    (hlt : ∀ i j : Fin k, i < j → B.G.M (some (.inl i)) (some (.inl j)) = some .lt)
    (q₀ : Q) (l : List (Fin k)) (hl : l.Pairwise (· < ·)) :
    ∃ t, ∀ j : Fin k, (∀ i ∈ l, B.G.M (some (.inl i)) (some (.inr j)) = some .gt) →
      Steps B ⟨[], q₀, l.map Sum.inl ++ [.inr j]⟩ ⟨[], t, [.inr j]⟩ := by
  -- push phase, then pop phase
  obtain ⟨T', q', hT', hrun₁⟩ := push_phase hpush hlt l hl [] q₀ (fun a _ => B.G.sharp_left _)
  obtain ⟨t, hrun₂⟩ := pop_phase hpop T' [] q'
  refine ⟨t, fun j hj => ?_⟩  -- t is fixed here, before j is given
  -- the push phase, with bⱼ left to read
  have h₁ : Steps B ⟨[], q₀, l.map Sum.inl ++ [.inr j]⟩ ⟨T' ++ [], q', [.inr j]⟩ :=
    hrun₁ [.inr j]
  -- then the pop phase, if every pushed symbol is ⋗ bⱼ
  refine h₁.trans (hrun₂ [.inr j] fun x hx => ?_)
  -- what was pushed are the letters aᵢ, i ∈ l, and each is ⋗ bⱼ
  have hx' : x.1 ∈ T'.map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [hT'] at hx'
  -- the symbol is aᵢ, with i ∈ l
  obtain ⟨i, hi, hix⟩ : ∃ i ∈ l, Sum.inl i = x.1 := by simpa using hx'
  rw [← hix]
  exact hj i hi  -- aᵢ ⋗ bⱼ by hypothesis

/-! +++++ ## A deterministic automaton cannot merge two sets -/

/-- +++++ Over a matrix with `aᵢ ⋖ aⱼ` for `i < j` and `aᵢ ⋗ bⱼ` for all `i`, `j`,
a deterministic OPA reaches, after `x_S` and with `bⱼ` still to be read, a
state `t S` that does not depend on `j`. If two sets have the same state,
the automaton accepts `x_S bⱼ` and `x_S′ bⱼ` together, for every `j`. -/
-- t(S) = t(S')   ⟹   ( x_S bⱼ ∈ L(B)  ⟺  x_S' bⱼ ∈ L(B)   ∀ j )
theorem det_separation {B : OPA (NSym k) Q} (hB : Deterministic B)
    (hlt : ∀ i j : Fin k, i < j → B.G.M (some (.inl i)) (some (.inl j)) = some .lt)
    (hgt : ∀ i j : Fin k, B.G.M (some (.inl i)) (some (.inr j)) = some .gt) :
    ∃ t : Finset (Fin k) → Q, ∀ S S', t S = t S' → ∀ j,
      (Accepts B ((nestWord S).map Sum.inl ++ [.inr j]) ↔
        Accepts B ((nestWord S').map Sum.inl ++ [.inr j])) := by
  obtain ⟨q₀, hq₀⟩ := hB.init.exists  -- q₀ is the initial state
  have hpush := fun p a => (hB.det_push p a).exists  -- every push transition exists
  have hpop := fun p r => (hB.det_pop p r).exists  -- every pop transition exists
  -- t(S) := state with empty stack after x_S, before bⱼ
  choose t ht using fun S : Finset (Fin k) =>
    prefix_run hpush hpop hlt q₀ (nestWord S) (nestWord_pairwise S)
  refine ⟨t, fun S S' hSS' j => ?_⟩
  -- from t(S), reading bⱼ leads to f
  obtain ⟨f, hf⟩ := last_phase hpush hpop (t S) (.inr j)
  -- if t(S₀) = t(S), the only run on x_S₀ bⱼ ends in f: accepted iff f ∈ F
  have key : ∀ S₀, t S₀ = t S →
      (Accepts B ((nestWord S₀).map Sum.inl ++ [.inr j]) ↔ f ∈ B.F) := by
    intro S₀ h₀
    -- hrun: the run on x_S₀ bⱼ, through t(S₀) = t(S), ends in f
    have hrun : Steps B ⟨[], q₀, (nestWord S₀).map Sum.inl ++ [.inr j]⟩ ⟨[], f, []⟩ :=
      (ht S₀ j fun i _ => hgt i j).trans (by rw [h₀]; exact hf)
    constructor
    · rintro ⟨qi, qf, hi, hfin, h⟩  -- an accepting run, from qi to qf
      obtain rfl := hB.init.unique hi hq₀  -- it starts in q₀, the only initial state
      obtain rfl := hB.steps_unique h hrun  -- it ends in f, since there is only one run
      exact hfin  -- so f ∈ F
    · intro hfin
      exact ⟨q₀, f, hq₀, hfin, hrun⟩  -- if f ∈ F, hrun is accepting
  rw [key S rfl, key S' hSS'.symm]  -- both sides mean f ∈ F

/-! +++++ ## Over `M` the matrix does the work -/

/-- +++++ Over `M` the universal automaton accepts `x_S bⱼ` iff `j ∉ S`. When
`j ∈ S`, the run pops the `a`'s above `aⱼ` and stops there: the cell
`M(aⱼ, bⱼ)` is empty. -/
-- x_S bⱼ ∈ L(U)   ⟺   j ∉ S
theorem accepts_univ_nestWord_iff (S : Finset (Fin k)) (j : Fin k) :
    Accepts (univOPA (nestAlph k)) ((nestWord S).map Sum.inl ++ [.inr j]) ↔ j ∉ S := by
  -- U has every push and pop, and M has aᵢ ⋖ aⱼ for i < j
  have hpush : ∀ (p : Unit) (a : NSym k), ∃ q, (univOPA (nestAlph k)).push p a q :=
    fun _ _ => ⟨(), trivial⟩
  have hpop : ∀ p r : Unit, ∃ q, (univOPA (nestAlph k)).pop p r q := fun _ _ => ⟨(), trivial⟩
  have hlt : ∀ i j : Fin k, i < j →
      (univOPA (nestAlph k)).G.M (some (.inl i)) (some (.inl j)) = some .lt := by
    intro i j h
    simp [univOPA, nestAlph, h]
  constructor
  -- ⟹ : let j ∈ S and write x_S = x_l₁ aⱼ x_l₂; the run gets stuck
  · intro hacc hj
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (mem_nestWord.mpr hj)  -- x_S = x_l₁ aⱼ x_l₂
    have hp := nestWord_pairwise S  -- its indices are increasing
    rw [hl] at hp
    -- so are those of l₁ j
    have hp₁ : (l₁ ++ [j]).Pairwise (· < ·) := by
      rw [List.pairwise_append] at hp ⊢
      exact ⟨hp.1, List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton] at hb
        exact hp.2.2 a ha b (hb ▸ List.mem_cons_self)⟩
    -- and those of l₂
    have hp₂ : l₂.Pairwise (· < ·) := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).2
    -- which are all larger than j
    have hj₂ : ∀ x ∈ l₂, j < x := (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1
    -- +++++ push `l₁` and `aⱼ`
    obtain ⟨Ta, qa, hTa, hrun₁⟩ := push_phase hpush hlt (l₁ ++ [j]) hp₁ [] ()
      (fun a _ => (nestAlph k).sharp_left _)
    -- after that the top is aⱼ, with some label p
    obtain ⟨p, Ta', rfl⟩ : ∃ p Ta', Ta = (Sum.inl j, p) :: Ta' := by
      cases Ta with
      | nil => simp at hTa
      | cons x Ta' =>
        obtain ⟨a, p⟩ := x
        simp only [List.map_cons, List.map_append, List.map_nil, List.reverse_append,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.cons.injEq] at hTa
        exact ⟨p, Ta', by rw [hTa.1]⟩
    -- +++++ push `l₂` on top of `aⱼ`
    obtain ⟨T₂, q₂, hT₂, hrun₂⟩ := push_phase hpush hlt l₂ hp₂ ((Sum.inl j, p) :: Ta') qa
      (fun a ha => hlt j a (hj₂ a (List.mem_of_mem_head? ha)))
    -- +++++ pop `l₂`: every `aᵢ` above `aⱼ` has `i ≠ j`
    obtain ⟨q₃, hrun₃⟩ := pop_phase hpop T₂ ((Sum.inl j, p) :: Ta') q₂
    -- what was pushed are letters aᵢ with i ∈ l₂, so i > j and aᵢ ⋗ bⱼ
    have hpops := hrun₃ [.inr j] (fun x hx => by
      have hx' : x.1 ∈ T₂.map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hT₂] at hx'
      obtain ⟨i, hi, hix⟩ : ∃ i ∈ l₂, Sum.inl i = x.1 := by simpa using hx'
      rw [← hix]
      have : i ≠ j := (hj₂ i hi).ne'
      simp [univOPA, nestAlph, nextSymbol, this])
    -- ⟨⊥, x_S bⱼ⟩ ⊢* ⟨… aⱼ, bⱼ⟩
    have hstuck : Steps (univOPA (nestAlph k)) ⟨[], (), (nestWord S).map Sum.inl ++ [.inr j]⟩
        ⟨(Sum.inl j, p) :: Ta', q₃, [.inr j]⟩ := by
      rw [hl]
      have h₁ := hrun₁ (l₂.map Sum.inl ++ [.inr j])  -- push l₁ and aⱼ, with x_l₂ bⱼ left to read
      have h₂ := hrun₂ [.inr j]  -- push l₂, with bⱼ left to read
      simp only [List.append_nil] at h₁
      simpa using h₁.trans (h₂.trans hpops)  -- the three parts together
    -- +++++ an accepting run would pass through that configuration
    obtain ⟨qi, qf, -, -, h⟩ := hacc  -- h: the accepting run
    -- U has one run: one of the two is the beginning of the other
    rcases Relation.ReflTransGen.total_of_right_unique
      (univOPA_deterministic (nestAlph k)).step_unique h hstuck with h' | h'
    -- acceptance first: no move follows it, but the other has a nonempty stack
    · cases steps_nil_nil h'
    -- acceptance after: the cell M(aⱼ, bⱼ) would have to be defined, but it is empty
    · have := cell_isSome_of_steps h'
      simp [univOPA, nestAlph, topSymbol, nextSymbol] at this
  -- ⟸ : j ∉ S, so every aᵢ is ⋗ bⱼ: push all, pop all, then push and pop bⱼ
  · intro hj
    -- push all, pop all
    obtain ⟨t, ht⟩ := prefix_run hpush hpop hlt () (nestWord S) (nestWord_pairwise S)
    obtain ⟨f, hf⟩ := last_phase hpush hpop t (.inr j)  -- then bⱼ
    refine ⟨(), f, Set.mem_univ _, Set.mem_univ _, (ht j fun i hi => ?_).trans hf⟩
    have : i ≠ j := fun e => hj (e ▸ mem_nestWord.mp hi)  -- i ∈ S and j ∉ S, so i ≠ j and aᵢ ⋗ bⱼ
    simp [univOPA, nestAlph, this]

/-- +++++ `x_S bⱼ` is compatible with `M` iff `j ∉ S`. -/
-- x_S bⱼ ∈ L^max(M)   ⟺   j ∉ S
theorem compatible_nestWord_iff (S : Finset (Fin k)) (j : Fin k) :
    Compatible (nestAlph k) ((nestWord S).map Sum.inl ++ [.inr j]) ↔ j ∉ S := by
  -- w compatible ⟺ U accepts w, then the theorem above
  rw [← accepts_univ_iff, accepts_univ_nestWord_iff]

/-! +++++ ## The lower bound for the extension of the matrix -/

/-- +++++ Over `M`, the words compatible with `M` are recognized by a
deterministic OPA with one state. -/
-- L^max(M) is recognized over M by a deterministic OPA with 1 state
theorem nest_one_state (k : ℕ) :
    ∃ A : OPA (NSym k) Unit, A.G = nestAlph k ∧ Deterministic A ∧
      ∀ w, Accepts A w ↔ Compatible (nestAlph k) w :=
  -- the automaton is U
  ⟨univOPA (nestAlph k), rfl, univOPA_deterministic _, fun _ => accepts_univ_iff⟩

/-- +++++ **Every deterministic OPA over `M′` that recognizes the words compatible
with `M` has at least `2 ^ k` states**, the alphabet having `2 k` letters.
`M′` is `M` with `k` cells added, and over `M` one state is enough
(`nest_one_state`). -/
-- A deterministic over M',  L(A) = L^max(M)   ⟹   |Q| ≥ 2^k
theorem card_ge_of_det_ext {Q : Type} [Fintype Q] (A : OPA (NSym k) Q)
    (hG : A.G = nestAlphExt k) (hA : Deterministic A)
    (hL : ∀ w, Accepts A w ↔ Compatible (nestAlph k) w) : 2 ^ k ≤ Fintype.card Q := by
  -- t(S): state after x_S;  ht: t(S) = t(S') ⟹ (x_S bⱼ ∈ L(A) ⟺ x_S' bⱼ ∈ L(A)) ∀ j
  -- the two arguments check that M' has  aᵢ ⋖ aⱼ (i < j)  and  aᵢ ⋗ bⱼ
  obtain ⟨t, ht⟩ := det_separation hA
    (by intro i j hij; rw [hG]; simp [nestAlphExt, hij]) (by intro i j; rw [hG]; rfl)
  -- S ↦ t(S) is injective:  t(S) = t(S')  ⟹  (j ∉ S ⟺ j ∉ S')  ⟹  S = S'
  have hinj : Function.Injective t := by
    intro S S' h  -- h: t(S) = t(S');  to prove: S = S'
    ext j  -- enough:  j ∈ S ⟺ j ∈ S'
    have := ht S S' h j  -- x_S bⱼ ∈ L(A)  ⟺  x_S' bⱼ ∈ L(A)
    rw [hL, hL, compatible_nestWord_iff, compatible_nestWord_iff] at this  -- j ∉ S  ⟺  j ∉ S'
    exact not_iff_not.mp this  -- remove the two negations
  -- 2^k subsets of {1, …, k}, all with different states
  calc 2 ^ k = Fintype.card (Finset (Fin k)) := by simp  -- number of subsets
    _ ≤ Fintype.card Q := Fintype.card_le_of_injective t hinj  -- injective ⟹ at most |Q|

/-! +++++ ## The extension of the matrix does not preserve determinism at a polynomial cost

The proof of Statement II.3.1 builds, from an OPA with `s` states over `M`
and a matrix `M′ ⊇ M`, an OPA over `M′` with `O(|Σ|²·s)` states, and ends:
"Furthermore, the transformation preserves determinism" (paper:3159). Read
with Def. I.2.3, that would give a deterministic OPA over `M′` with
`O(|Σ|²·s)` states for every deterministic one over `M`. No such bound
holds, whatever the construction: for every constant `c` there are a
one-state deterministic OPA and a larger matrix for which every
deterministic OPA over that matrix has more than `c·|Σ|²·s` states. -/

-- 4k³ < 2^k  for k ≥ 14
theorem four_mul_cube_lt_two_pow : ∀ k : ℕ, 14 ≤ k → 4 * k ^ 3 < 2 ^ k := by
  intro k hk
  -- induction on k, from 14
  induction k, hk using Nat.le_induction with
  | base => norm_num  -- 4·14³ < 2^14
  | succ k hk ih =>
    have h₂ : 14 * k ^ 2 ≤ k ^ 3 := by  -- since k ≥ 14
      calc 14 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
        _ = k ^ 3 := by ring
    have h₃ : 3 * k + 1 ≤ k ^ 2 := by nlinarith
    have h₄ : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith  -- (k + 1)³ ≤ 2k³
    calc 4 * (k + 1) ^ 3 ≤ 4 * (2 * k ^ 3) := Nat.mul_le_mul_left 4 h₄
      _ = 2 * (4 * k ^ 3) := by ring
      _ < 2 * 2 ^ k := by omega  -- induction: 4k³ < 2^k
      _ = 2 ^ (k + 1) := by ring

/-- +++++ **No extension of the matrix preserves determinism with `O(|Σ|²·s)`
states.** For every `c` there are an alphabet, two matrices `M ⊆ M′` and a
deterministic OPA `A` over `M`, with one state, such that every
deterministic OPA over `M′` that recognizes the language of `A` has more
than `c·|Σ|²·s` states. -/
-- ∀ c ∃ k:  1 state over M,  but |Q'| > c·|Σ|²·s over M'  for every deterministic A'
theorem ext_not_det_preserving (c : ℕ) :
    ∃ (k : ℕ) (A : OPA (NSym k) Unit), A.G = nestAlph k ∧ Deterministic A ∧
      (nestAlph k).Sub (nestAlphExt k) ∧
      ∀ (Q' : Type) [Fintype Q'] (A' : OPA (NSym k) Q'), A'.G = nestAlphExt k →
        Deterministic A' → (∀ w, Accepts A' w ↔ Accepts A w) →
        c * Fintype.card (NSym k) ^ 2 * Fintype.card Unit < Fintype.card Q' := by
  -- k = max(c, 14)
  refine ⟨max c 14, univOPA _, rfl, univOPA_deterministic _, nestAlph_sub_ext _, ?_⟩
  intro Q' _ A' hG hA' hL  -- A': any deterministic OPA over M' for the same language
  have hk : 14 ≤ max c 14 := le_max_right _ _
  have hc : c ≤ max c 14 := le_max_left _ _
  generalize max c 14 = k at *  -- call it k
  have hcard := card_ge_of_det_ext A' hG hA' fun w => (hL w).trans accepts_univ_iff  -- |Q'| ≥ 2^k
  calc c * Fintype.card (NSym k) ^ 2 * Fintype.card Unit = 4 * c * k ^ 2 := by  -- |Σ| = 2k, s = 1
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
        ring
    _ ≤ 4 * k * k ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hc)  -- c ≤ k
    _ = 4 * k ^ 3 := by ring  -- 4k·k² = 4k³
    _ < 2 ^ k := four_mul_cube_lt_two_pow k hk  -- since k ≥ 14
    _ ≤ Fintype.card Q' := hcard  -- lower bound 2^k

/-! +++++ ## The lower bound for the union

The same, for the union in the form of Statement I.1.1 ("an OPL whose OPM is
contained in `M₁ ∪ M₂`"). The second matrix `M₂` has the new cells `aᵢ ⋗ bᵢ`
and nothing else, and `L₂` is the set of the words compatible with it: the
words `aᵢ bᵢ`, besides the empty word and the single letters. So `L₂` really
uses the new cells, and an automaton for `L ∪ L₂` has to have them in its
matrix: with `L₂ = ∅` the statement would be empty, since `L` is recognized
over `M`. The words `aᵢ bᵢ` cost `k` sets: `∅` and the singletons are no
longer told apart, and the bound is `2 ^ k - k`. -/

/-- +++++ `M₂`: the cells `aᵢ ⋗ bᵢ` alone. -/
def diagCellsAlph (k : ℕ) : OPAlphabet (NSym k) where
  M
    | none, none => some .eq  -- # ≐ #
    | none, some _ => some .lt  -- # ⋖ a
    | some _, none => some .gt  -- a ⋗ #
    | some (.inl i), some (.inr j) => if i = j then some .gt else none  -- aᵢ ⋗ bᵢ;  ∅ if i ≠ j
    | some (.inl _), some (.inl _) => none
    | some (.inr _), some _ => none
  sharp_left _ := rfl
  sharp_right _ := rfl
  sharp_sharp := rfl

-- M and M₂ are compatible
theorem nestAlph_compatible_diagCells (k : ℕ) :
    (nestAlph k).Compatible (diagCellsAlph k) := by
  intro a b r₁ r₂ h₁ h₂
  -- compare the two matrices cell by cell
  rcases a with _ | (i | i) <;> rcases b with _ | (j | j) <;>
    simp_all [nestAlph, diagCellsAlph]

/-- +++++ Over `M₂`, the words compatible with `M₂` are recognized by a
deterministic OPA with one state. -/
theorem diagCells_one_state (k : ℕ) :
    ∃ A : OPA (NSym k) Unit, A.G = diagCellsAlph k ∧ Deterministic A ∧
      ∀ w, Accepts A w ↔ Compatible (diagCellsAlph k) w :=
  -- the automaton is U, over M₂
  ⟨univOPA (diagCellsAlph k), rfl, univOPA_deterministic _, fun _ => accepts_univ_iff⟩

/-- +++++ Two letters `a ⋗ b` run through a matrix: push, pop, push, pop. -/
-- a ⋗ b   ⟹   ab ∈ L(U)
theorem univ_accepts_gt_pair (Γ : OPAlphabet α) (a b : α)
    (h : Γ.M (some a) (some b) = some .gt) : Accepts (univOPA Γ) [a, b] :=
  -- the run: push a, pop a, push b, pop b
  ⟨(), (), Set.mem_univ _, Set.mem_univ _,
    Relation.ReflTransGen.head (Step.push (q := ()) (Γ.sharp_left a) trivial)
      (Relation.ReflTransGen.head (Step.pop (r := ()) h trivial)
        (Relation.ReflTransGen.head (Step.push (q := ()) (Γ.sharp_left b) trivial)
          (Relation.ReflTransGen.head (Step.pop (r := ()) (Γ.sharp_right b) trivial)
            Relation.ReflTransGen.refl)))⟩

/-- +++++ Two letters `a ⋖ b` run through a matrix: push, push, pop, pop. -/
-- a ⋖ b   ⟹   ab ∈ L(U)
theorem univ_accepts_lt_pair (Γ : OPAlphabet α) (a b : α)
    (h : Γ.M (some a) (some b) = some .lt) : Accepts (univOPA Γ) [a, b] :=
  -- the run: push a, push b, pop b, pop a
  ⟨(), (), Set.mem_univ _, Set.mem_univ _,
    Relation.ReflTransGen.head (Step.push (q := ()) (Γ.sharp_left a) trivial)
      (Relation.ReflTransGen.head (Step.push (q := ()) h trivial)
        (Relation.ReflTransGen.head (Step.pop (r := ()) (Γ.sharp_right b) trivial)
          (Relation.ReflTransGen.head (Step.pop (r := ()) (Γ.sharp_right a) trivial)
            Relation.ReflTransGen.refl)))⟩

/-- +++++ A word `x_S bⱼ` with `j ∈ S` and `S` not a singleton is not compatible
with `M₂`: it has two `a`'s in a row. -/
-- j ∈ S,  |S| ≠ 1   ⟹   x_S bⱼ ∉ L^max(M₂)
theorem not_compatible_diagCells {S : Finset (Fin k)} {j : Fin k} (hj : j ∈ S)
    (hS : S.card ≠ 1) :
    ¬ Compatible (diagCellsAlph k) ((nestWord S).map Sum.inl ++ [.inr j]) := by
  intro hc  -- hc: suppose it is compatible
  -- some i ∈ S is different from j
  obtain ⟨i, hi, hij⟩ : ∃ i ∈ S, i ≠ j := by
    by_contra hall  -- otherwise S = {j}, against |S| ≠ 1
    exact hS (Finset.card_eq_one.mpr ⟨j, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj, fun x hx => by_contra fun hne => hall ⟨x, hx, hne⟩⟩⟩)
  have hi' := mem_nestWord.mpr hi  -- i and j occur in x_S
  have hj' := mem_nestWord.mpr hj
  generalize nestWord S = l at hc hi' hj'  -- l: the list of the indices of x_S
  match l, hi', hj' with
  | [a], hi', hj' =>  -- one letter: i = j, impossible
    rw [List.mem_singleton] at hi' hj'
    exact hij (hi'.trans hj'.symm)  -- against i ≠ j
  | a :: b :: l, _, _ =>  -- two a's in a row: M₂(a, a') = ∅
    -- Def. I.1.6(i) on the first two letters: their cell would be defined
    have := hc.1 (.inl a) (.inl b) ⟨[], l.map Sum.inl ++ [.inr j], by simp⟩
    simp [diagCellsAlph] at this

/-- +++++ **Every deterministic OPA for `L ∪ L₂` over a matrix contained in
`M ∪ M₂` has at least `2 ^ k - k` states.** `L` and `L₂` are the words
compatible with `M` and with `M₂`, each recognized by a deterministic OPA
with one state over its own matrix (`nest_one_state`,
`diagCells_one_state`), and the two matrices are compatible
(`nestAlph_compatible_diagCells`). -/
-- A deterministic, matrix ⊆ M ∪ M₂,  L(A) = L^max(M) ∪ L^max(M₂)   ⟹   |Q| ≥ 2^k − k
theorem card_ge_of_det_union {Q : Type} [Fintype Q] (A : OPA (NSym k) Q)
    (hsub : A.G.Sub (unionM (nestAlph k) (diagCellsAlph k))) (hA : Deterministic A)
    (hL : ∀ w, Accepts A w ↔ Compatible (nestAlph k) w ∨ Compatible (diagCellsAlph k) w) :
    2 ^ k ≤ Fintype.card Q + k := by
  -- +++++ a cell between two consecutive letters of an accepted word is in the matrix
  have hcell : ∀ a b : NSym k, Accepts A [a, b] → ∀ r,
      (unionM (nestAlph k) (diagCellsAlph k)).M (some a) (some b) = some r →
      A.G.M (some a) (some b) = some r := by
    intro a b hab r hr
    -- ab accepted ⟹ compatible ⟹ the cell (a, b) of A is defined, say r'
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp ((compatible_of_accepts hab).1 a b ⟨[], [], rfl⟩)
    have hu := hsub _ _ _ hr'  -- the union has r' there too
    rw [hr']
    exact hu.symm.trans hr  -- so r' = r
  -- aᵢaⱼ ∈ L(A) for i < j, so aᵢ ⋖ aⱼ is in the matrix of A
  have hlt : ∀ i j : Fin k, i < j → A.G.M (some (.inl i)) (some (.inl j)) = some .lt := by
    intro i j hij
    -- aᵢaⱼ is accepted by U over M, hence compatible with M, hence in L(A)
    refine hcell _ _ ((hL _).mpr (Or.inl (accepts_univ_iff.mp
      (univ_accepts_lt_pair _ _ _ (by simp [nestAlph, hij]))))) _ (by simp [unionM, nestAlph, hij])
  -- aᵢbⱼ ∈ L(A) for all i, j, so aᵢ ⋗ bⱼ is in the matrix of A
  have hgt : ∀ i j : Fin k, A.G.M (some (.inl i)) (some (.inr j)) = some .gt := by
    intro i j
    by_cases e : i = j  -- i = j or not
    -- i = j:  aᵢbᵢ is compatible with M₂
    · refine hcell _ _ ((hL _).mpr (Or.inr (accepts_univ_iff.mp
        (univ_accepts_gt_pair _ _ _ (by simp [diagCellsAlph, e]))))) _
        (by simp [unionM, nestAlph, diagCellsAlph, e])
    -- i ≠ j:  aᵢbⱼ is compatible with M
    · refine hcell _ _ ((hL _).mpr (Or.inl (accepts_univ_iff.mp
        (univ_accepts_gt_pair _ _ _ (by simp [nestAlph, e]))))) _ (by simp [unionM, nestAlph, e])
  obtain ⟨t, ht⟩ := det_separation hA hlt hgt  -- t(S) as in det_separation
  -- +++++ two sets with the same state have the same elements, unless one is a singleton
  have hmem : ∀ S S' : Finset (Fin k), S.card ≠ 1 → t S = t S' → ∀ j, j ∈ S → j ∈ S' := by
    intro S S' hS h j hj
    by_contra hj'  -- suppose j ∉ S'
    -- then x_S' bⱼ is compatible with M, so it is accepted
    have hacc : Accepts A ((nestWord S').map Sum.inl ++ [.inr j]) :=
      (hL _).mpr (Or.inl ((compatible_nestWord_iff S' j).mpr hj'))
    -- then x_S bⱼ is accepted too: it is compatible with M or with M₂
    rcases (hL _).mp ((ht S S' h j).mpr hacc) with h₁ | h₂
    · exact (compatible_nestWord_iff S j).mp h₁ hj  -- with M: then j ∉ S, contradiction
    · exact not_compatible_diagCells hj hS h₂  -- with M₂: excluded, since |S| ≠ 1
  -- S ↦ t(S) is injective on the sets with |S| ≠ 1
  have hinj : Function.Injective fun S : {S : Finset (Fin k) // S.card ≠ 1} => t S.1 := by
    intro S S' h  -- h: t(S) = t(S');  to prove: S = S'
    apply Subtype.ext
    ext j
    exact ⟨hmem S.1 S'.1 S.2 h j, hmem S'.1 S.1 S'.2 h.symm j⟩  -- both inclusions, from hmem
  have hle := Fintype.card_le_of_injective _ hinj  -- so those sets are at most |Q|
  -- those sets are 2^k − k
  have hcard : Fintype.card {S : Finset (Fin k) // S.card ≠ 1} = 2 ^ k - k := by
    -- all the subsets, minus those with one element
    rw [Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_finset_len]
    simp
  omega  -- 2^k − k ≤ |Q|

end DetExtension

end OPL
