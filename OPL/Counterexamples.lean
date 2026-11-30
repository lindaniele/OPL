/- +++++
  OPL/Counterexamples.lean

  Counterexamples: each result shows that a hypothesis is needed.

  This is the reduced file of the branch `core`. It keeps two results and
  what they use.
  * `no_finite_opa_diag`: over infinitely many letters, moving a language to
    a larger matrix cannot be done with finitely many states.
  * `opl_union_contained_infinite_false`: the union in the form of
    Statement I.1.1 ("an OPL whose OPM is contained in `M₁ ∪ M₂`") fails over
    an infinite alphabet.

  The other counterexamples (the first `IsOPL`, the MSO statements, the
  statements over the exact matrix `M₁ ∪ M₂`, the product over the union,
  `≐`-acyclicity and grammars, the checks on Fig. I.4.1) are on the branch
  `main`. A name mentioned in a comment below and not found here is there.
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Finite.Prod
import OPL.Statements

namespace OPL
namespace Counterexamples

open Relation

/-! ++ ## Finitely many states, infinitely many letters

The paper's Statement II.3.1 moves an OPA to a larger matrix with
`O(|Σ|²·s)` states (paper:3125-3127): the new states remember a lookback and
a lookahead letter. Over infinitely many letters that cannot be done with
finitely many states.

Letters are the naturals. In `diagAlph`, `aᵢ ⋗ aⱼ` holds only for `i = j`.
The words that run through `diagAlph` are recognized by a one-state OPA over
`diagAlph`, but by no finite OPA over a matrix with `aᵢ ⋗ aⱼ` everywhere: by
the pigeonhole principle two letters `aᵢ`, `aᵢ'` lead to the same states,
and then `aᵢ' aᵢ` is accepted whenever `aᵢ aᵢ` is. -/

/-- ++ Letters `a₀, a₁, …`; `aᵢ ⋗ aⱼ` only for `i = j`. -/
def diagAlph : OPAlphabet ℕ where
  M
    | none, none => some .eq  -- # ≐ #
    | none, some _ => some .lt  -- # ⋖ a
    | some _, none => some .gt  -- a ⋗ #
    | some i, some j => if i = j then some .gt else none  -- aᵢ ⋗ aᵢ;  ∅ if i ≠ j
  sharp_left _ := rfl
  sharp_right _ := rfl
  sharp_sharp := rfl

-- i' ≠ i   ⟹   aᵢ' aᵢ ∉ L(U)   (U over the diagonal matrix)
theorem not_accepts_diag {i i' : ℕ} (hne : i' ≠ i) :
    ¬ Accepts (univOPA diagAlph) [i', i] := by
  rintro ⟨_, _, _, _, h⟩  -- suppose it is accepted: h is the run
  -- no move, or a first move
  rcases h.cases_head with h | ⟨c, h₁, h₂⟩
  · cases h  -- no move: the input is not empty
  · cases h₁ with
    -- after the push of aᵢ' the cell M(aᵢ', aᵢ) is empty: no second move
    | push _ _ =>
      -- after the push: no move, or a second one
      rcases h₂.cases_head with h | ⟨c', h₃, _⟩
      · cases h  -- no move: the input is not empty
      · cases h₃ with
        -- the second move reads M₁(aᵢ', aᵢ), which is empty
        | push hM _ => simp [univOPA, diagAlph, topSymbol, hne] at hM
        | shift hM _ => simp [univOPA, diagAlph, hne] at hM
        | pop hM _ => simp [univOPA, diagAlph, nextSymbol, hne] at hM

/-- ++ Over the naturals, no OPA with finitely many states whose matrix has
`aᵢ ⋗ aⱼ` everywhere accepts every `aᵢ aᵢ` and only words that run through
the diagonal matrix. -/
-- M(aᵢ, aⱼ) = ⋗ everywhere,  aᵢaᵢ ∈ L(A) ∀ i,  L(A) ⊆ L(U),  Q finite   ⟹   contradiction
theorem no_finite_opa_diag {Q : Type} [Finite Q] (A : OPA ℕ Q)
    (hM : ∀ i j, A.G.M (some i) (some j) = some .gt)
    (hsub : ∀ w, Accepts A w → Accepts (univOPA diagAlph) w)
    (hall : ∀ i, Accepts A [i, i]) : False := by
  -- f(i) = { (p, q) : p ∈ I, q ∈ δ_push(p, aᵢ) }
  let f : ℕ → Set (Q × Q) := fun i => {p | p.1 ∈ A.I ∧ A.push p.1 i p.2}
  -- infinitely many i, finitely many values: f(i) = f(i') with i ≠ i'
  obtain ⟨i, i', hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨qi, qf, hi, hfin, h⟩ := hall i  -- h: accepting run on aᵢaᵢ
  -- first move: it is the push of aᵢ
  rcases h.cases_head with h | ⟨c, h₁, h₂⟩
  · cases h  -- no move: the input is not empty
  · cases h₁ with
    | push _ hp =>
      -- second move: it is a pop, because aᵢ ⋗ aᵢ
      rcases h₂.cases_head with h | ⟨c', h₃, h₄⟩
      · cases h  -- no move: the input is not empty
      · cases h₃ with
        | push hM' _ => simp [topSymbol, hM] at hM'  -- push: the cell is ⋗, not ⋖
        | shift hM' _ => simp [hM] at hM'  -- shift: the cell is ⋗, not ≐
        -- after the first push and pop: replace aᵢ with aᵢ', so aᵢ' aᵢ is accepted too
        | pop _ hpop =>
          have hmem : (qi, _) ∈ f i := ⟨hi, hp⟩  -- qi and the state after the push are in f(i)
          rw [hf] at hmem  -- hence in f(i')
          -- so A accepts aᵢ'aᵢ, hence U does, but it does not
          exact not_accepts_diag hne.symm (hsub [i', i] ⟨qi, qf, hmem.1, hfin,
            ReflTransGen.head (Step.push (A.G.sharp_left i') hmem.2)
              (ReflTransGen.head (Step.pop (by simpa [nextSymbol] using hM i' i) hpop) h₄)⟩)

-- L(U) is an OPL: one state
theorem isOPL_univ {α : Type} (Γ : OPAlphabet α) : IsOPL Γ (lang (univOPA Γ)) :=
  ⟨Unit, inferInstance, univOPA Γ, rfl, fun _ => Iff.rfl⟩  -- U has one state, hence finitely many

/-! +++++ ## The union in the paper's form needs a finite alphabet too

`opl_union_infinite_false` refutes the union over the exact matrix
`M₁ ∪ M₂`, with `L₂ = ∅`. It says nothing about the form of Statement I.1.1,
"an OPL whose OPM is contained in `M₁ ∪ M₂`" (paper:552-553): `L₁ ∪ ∅ = L₁`
is an OPL over `M₁`. Here that form is refuted as well.

Letters are the naturals. `M₁` is the diagonal (`diagAlph`) and `M₂` its
complement (`offAlph`): two compatible matrices with no letter cell in
common, whose union is total. `Lᵢ` is the set of words that run through
`Mᵢ`. A word of two letters is in one of the two languages, so an automaton
for `L₁ ∪ L₂` reads every cell: its matrix, being contained in the union,
is the total one. With finitely many states, two letters `aᵢ ≠ aᵢ'` are
pushed from the same initial states to the same states, and then `aᵢ'` can
replace `aᵢ` at the beginning of any accepted word. But `aᵢ aᵢ aᵢ` is in
`L₁`, and `aᵢ' aᵢ aᵢ` is in neither language.

For the intersection the paper's form holds over any alphabet
(`isOPL_inter_meet`). So the two halves of that sentence of Statement I.1.1
differ: `∩` never needs a finite alphabet, `∪` always does. -/

/-- +++++ Letters `a₀, a₁, …`; `aᵢ ⋗ aⱼ` only for `i ≠ j`: the complement of
`diagAlph`. -/
def offAlph : OPAlphabet ℕ where
  M
    | none, none => some .eq  -- # ≐ #
    | none, some _ => some .lt  -- # ⋖ a
    | some _, none => some .gt  -- a ⋗ #
    | some i, some j => if i = j then none else some .gt  -- aᵢ ⋗ aⱼ if i ≠ j;  ∅ if i = j
  sharp_left _ := rfl
  sharp_right _ := rfl
  sharp_sharp := rfl

-- the two matrices are compatible: no letter cell in common
theorem compatible_diag_off : diagAlph.Compatible offAlph := by
  intro a b r₁ r₂ h₁ h₂
  -- compare the two matrices cell by cell
  rcases a with _ | i <;> rcases b with _ | j <;>
    simp [diagAlph, offAlph] at h₁ h₂ <;> simp_all

-- (M₁ ∪ M₂)(aᵢ, aⱼ) = ⋗  for all i, j
theorem unionM_diag_off (i j : ℕ) :
    (unionM diagAlph offAlph).M (some i) (some j) = some .gt := by
  by_cases h : i = j <;> simp [unionM, diagAlph, offAlph, h]  -- i = j: from M₁;  i ≠ j: from M₂

-- aᵢ ⋗ aⱼ   ⟹   aᵢaⱼ ∈ L(U)
theorem univ_accepts_pair (Γ : OPAlphabet ℕ) (i j : ℕ) (h : Γ.M (some i) (some j) = some .gt) :
    Accepts (univOPA Γ) [i, j] :=
  ⟨(), (), Set.mem_univ _, Set.mem_univ _,
    -- the run: push aᵢ, pop, push aⱼ, pop
    ReflTransGen.head (Step.push (q := ()) (Γ.sharp_left i) trivial)
      (ReflTransGen.head (Step.pop (r := ()) h trivial)
        (ReflTransGen.head (Step.push (q := ()) (Γ.sharp_left j) trivial)
          (ReflTransGen.head (Step.pop (r := ()) (Γ.sharp_right j) trivial)
            ReflTransGen.refl)))⟩

-- aᵢ ⋗ aᵢ   ⟹   aᵢaᵢaᵢ ∈ L(U)
theorem univ_accepts_iii (Γ : OPAlphabet ℕ) (i : ℕ) (h : Γ.M (some i) (some i) = some .gt) :
    Accepts (univOPA Γ) [i, i, i] :=
  ⟨(), (), Set.mem_univ _, Set.mem_univ _,
    -- the run: push and pop, three times
    ReflTransGen.head (Step.push (q := ()) (Γ.sharp_left i) trivial)
      (ReflTransGen.head (Step.pop (r := ()) h trivial)
        (ReflTransGen.head (Step.push (q := ()) (Γ.sharp_left i) trivial)
          (ReflTransGen.head (Step.pop (r := ()) h trivial)
            (ReflTransGen.head (Step.push (q := ()) (Γ.sharp_left i) trivial)
              (ReflTransGen.head (Step.pop (r := ()) (Γ.sharp_right i) trivial)
                ReflTransGen.refl)))))⟩

/-- +++++ Over a matrix with `aᵢ ⋗ aⱼ` everywhere, an OPA with finitely many
states cannot tell two of the infinitely many letters apart when they come
first: one can replace the other at the beginning of any accepted word of
at least two letters. The first letter is pushed and popped at once, and
only the states reached by that push are left of it. -/
-- ∃ i ≠ i':   aᵢ b y ∈ L(A)   ⟹   aᵢ' b y ∈ L(A)     ∀ b, y
theorem exists_ne_first_letter {Q : Type} [Finite Q] (A : OPA ℕ Q)
    (hM : ∀ i j, A.G.M (some i) (some j) = some .gt) :
    ∃ i i', i ≠ i' ∧ ∀ b y, Accepts A (i :: b :: y) → Accepts A (i' :: b :: y) := by
  -- f(i) = { (p, q) : p ∈ I, q ∈ δ_push(p, aᵢ) };  f(i) = f(i') for some i ≠ i'
  let f : ℕ → Set (Q × Q) := fun i => {p | p.1 ∈ A.I ∧ A.push p.1 i p.2}
  obtain ⟨i, i', hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨i, i', hne, ?_⟩
  rintro b y ⟨qi, qf, hi, hfin, h⟩  -- b y: what comes after the first letter;  h: accepting run
  -- first move: it is the push of aᵢ
  rcases h.cases_head with h | ⟨c, h₁, h₂⟩
  · cases h
  · cases h₁ with
    | push _ hp =>
      -- second move: it is a pop, because aᵢ ⋗ b
      rcases h₂.cases_head with h | ⟨c', h₃, h₄⟩
      · cases h
      · cases h₃ with
        | push hM' _ => simp [topSymbol, hM] at hM'
        | shift hM' _ => simp [hM] at hM'
        -- push aᵢ' to the same state, pop it, and go on with the same run
        | pop _ hpop =>
          have hmem : (qi, _) ∈ f i := ⟨hi, hp⟩  -- qi and the state after the push are in f(i)
          rw [hf] at hmem  -- hence in f(i')
          -- push aᵢ' to that state, pop it as before, then the same run
          exact ⟨qi, qf, hmem.1, hfin,
            ReflTransGen.head (Step.push (A.G.sharp_left i') hmem.2)
              (ReflTransGen.head (Step.pop (by simpa [nextSymbol] using hM i' b) hpop) h₄)⟩

/-- +++++ Statement I.1.1 for the union, in the paper's form ("an OPL whose OPM is
contained in `M₁ ∪ M₂`"), does not hold over an infinite alphabet. -/
-- not true that L₁ ∪ L₂ is always an OPL over some M ⊆ M₁ ∪ M₂   (Σ = ℕ)
theorem opl_union_contained_infinite_false :
    ¬ ∀ {Γ₁ Γ₂ : OPAlphabet ℕ}, Γ₁.Compatible Γ₂ → ∀ {L₁ L₂ : Language ℕ},
      IsOPL Γ₁ L₁ → IsOPL Γ₂ L₂ → ∃ Γ, Γ.Sub (unionM Γ₁ Γ₂) ∧ IsOPL Γ (L₁ + L₂) := by
  intro h
  -- suppose it is, for the diagonal M₁ and its complement M₂, with Lᵢ = L^max(Mᵢ)
  obtain ⟨Γ, hsub, Q, _, A, rfl, hA⟩ :=
    h compatible_diag_off (isOPL_univ diagAlph) (isOPL_univ offAlph)
  have hacc : ∀ w, Accepts A w ↔
      Accepts (univOPA diagAlph) w ∨ Accepts (univOPA offAlph) w :=
    -- L(A) = L₁ ∪ L₂
    fun w => (hA w).symm.trans (Language.mem_add _ _ _)
  -- +++++ a word of two letters is in one of the two languages, so every cell is read
  have hM : ∀ i j, A.G.M (some i) (some j) = some .gt := by
    intro i j
    have hij : Accepts A [i, j] := by  -- aᵢaⱼ is accepted by A
      rw [hacc]
      by_cases e : i = j
      · subst e
        exact Or.inl (univ_accepts_pair _ i i (by simp [diagAlph]))  -- i = j: it is in L₁
      · exact Or.inr (univ_accepts_pair _ i j (by simp [offAlph, e]))  -- i ≠ j: it is in L₂
    -- accepted ⟹ compatible ⟹ the cell of A is defined, say r
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((compatible_of_accepts hij).1 i j ⟨[], [], rfl⟩)
    have hu := hsub _ _ _ hr  -- the union has r there too, and the union has ⋗
    rw [unionM_diag_off] at hu
    rw [hr]
    exact hu.symm  -- so r = ⋗
  -- replace aᵢ with aᵢ' in aᵢaᵢaᵢ ∈ L₁:  aᵢ' aᵢ aᵢ ∈ L₁ ∪ L₂
  obtain ⟨i, i', hne, hswap⟩ := exists_ne_first_letter A hM
  have h3 : Accepts A [i, i, i] :=  -- aᵢaᵢaᵢ is in L₁, so A accepts it
    (hacc _).mpr (Or.inl (univ_accepts_iii _ i (by simp [diagAlph])))
  -- then A accepts aᵢ'aᵢaᵢ, which is in L₁ or in L₂
  rcases (hacc _).mp (hswap i [i] h3) with hd | ho
  · -- +++++ `aᵢ' aᵢ` are consecutive, and not related in the diagonal matrix
    have := (compatible_of_accepts hd).1 i' i ⟨[], [i], rfl⟩
    simp [univOPA, diagAlph, hne.symm] at this  -- but M₁(aᵢ', aᵢ) = ∅
  · -- +++++ `aᵢ aᵢ` are consecutive, and not related off the diagonal
    have := (compatible_of_accepts ho).1 i i ⟨[i'], [], rfl⟩
    simp [univOPA, offAlph] at this  -- but M₂(aᵢ, aᵢ) = ∅

end Counterexamples
end OPL
