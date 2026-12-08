/- +++++
  OPL/Statements.lean

  Statements of Part I of the paper, and the union of two matrices.

  This is the reduced file of the branch `core`: every statement here is
  proved. It keeps the correspondence between runs and supports
  (`accepts_iff_support`), "an accepted word is compatible"
  (`accepts_compatible`), and intersection, union and complement of
  Statement I.1.1 (`opl_inter`, `opl_union`, `opl_compl`, `opl_compl_total`).

  On the branch `main` this file also has the homomorphisms (`opl_hom`) and
  the nine statements that are still open there: concatenation and star,
  Sec. I.3 (grammars) and Sec. I.4 (logic). A name mentioned in a comment
  below and not found here is on `main`.
-/
import OPL.Automaton
import OPL.RunSupport
import OPL.Forcing
import OPL.Product
import OPL.Union
import OPL.ExtendMatrix
import OPL.Determinization
import OPL.Complement

namespace OPL

open scoped Computability

variable {α : Type}

/-! ## operations on languages

these are Mathlib's on `Language α`, not redefined here: `L₁ + L₂` union,
`L₁ ⊓ L₂` intersection, `L₁ * L₂` concatenation, `L∗` Kleene star, `Lᶜ` absolute
complement, `L₁ - L₂` difference, `Language.map f L` homomorphic image. the win
isn't in the defs — those were five lines — but in the lemmas about `++`,
`flatten` and `List.map` that come with them. -/

/-- complement *relative* to the universe of the compatible words: the form in
which the paper states the closure (`L₁max \ L₁`). -/
-- L^max(M) ∖ L
def Lcompl (Γ : OPAlphabet α) (L : Language α) : Language α :=
  maxLang Γ - L

/-- union of two matrices (sec. I.1).

DECISIONE 14,the union is *defined* by taking `Γ₁` where it's defined. with
DECISIONE 2 a matrix can't have conflicts, so the paper' set-theoretic union isn't
represeìtable as is. `unionM` gives the right matrix exactly when `Γ₁` and `Γ₂` are
compatible — which is what the paper assumeìanywhee i uses the union. outside
that case `unionM` is not he union, so the statements always use it under
`Γ₁.Compatible Γ₂`. -/
def unionM (Γ₁ Γ₂ : OPAlphabet α) : OPAlphabet α where
  -- (M₁ ∪ M₂)(a, b) = M₁(a, b) if defined, otherwise M₂(a, b)
  M a b := match Γ₁.M a b with
    | some r => some r
    | none => Γ₂.M a b
  sharp_left a := by simp only [Γ₁.sharp_left a]
  sharp_right a := by simp only [Γ₁.sharp_right a]
  sharp_sharp := by simp only [Γ₁.sharp_sharp]

/-! ## sec. I.2 — bridge between operational semantics and supports

not a numbered lemma of the paper, but implicit all over sec. I.2 and needed by
every proof that goes from runs to supports ,,,,,,,,
t piece of infrastructure to build, it pays off everywhere. -/

/-! ### Correction of 2026-09-30 (session 2b)

The first statement of this theorem was false in the direction `←`
(`Examples.accepts_iff_support_false`): `univAutomaton` has a support for
`n n` but does not accept it, because `M(n, n)` is empty. `HasSupport`
records transitions only, while the paper pairs a support with the chain
it reduces (Def. I.2.2; paper:834-838). Requiring "`#[w]#` is a chain"
would not fix it either: a run never reads `M(#, #)`
(`Examples.not_isChain_sharp_sharp`).

The corrected statement uses `ChainSupport` (DECISIONE 17) and is the
instance `a = #`, `y = []` of the general correspondence
`stepsAbove_iff_chainSupport` (OPL/RunSupport.lean).

Former statement, kept for the record (false; see
`Examples.accepts_iff_support_false`):

```
  theorem accepts_iff_support {Q : Type} (A : OPA α Q) (w : List α) (hw : w ≠ []) :
      (∃ qi qf, qi ∈ A.I ∧ qf ∈ A.F ∧ Steps A ⟨[], qi, w⟩ ⟨[], qf, []⟩) ↔
      (∃ qi qf, qi ∈ A.I ∧ qf ∈ A.F ∧ HasSupport A qi w qf)
```
-/

/-- An accepting run on a nonempty `w` is exactly a chain support for
`#[w]#` from an initial to a final state. "Chain" is meant up to the
outermost cell `M(#, #)`, which no move reads (DECISIONE 17). -/
-- w ≠ ε:   ⟨⊥, qi, w⟩ ⊢* ⟨⊥, qf, #⟩   ⟺   qi ↝ qf support for #[w]#
theorem accepts_iff_support {Q : Type} (A : OPA α Q) (w : List α) (hw : w ≠ []) :
    (∃ qi qf, qi ∈ A.I ∧ qf ∈ A.F ∧ Steps A ⟨[], qi, w⟩ ⟨[], qf, []⟩) ↔
    (∃ qi qf, qi ∈ A.I ∧ qf ∈ A.F ∧ ∃ d, ChainSupport A d none qi w qf none) :=
  accepts_iff_chainSupport A hw  -- proved in RunSupport.lean

/-! ++ ### Correction of 2026-10-06 (session 3a): `accepts_compatible`

The first statement was false for two independent reasons
(`Examples.accepts_compatible_false`):

1. `Compatible` quantified the delimiters of Def. I.1.6(ii) freely. Fixed
   in `Alphabet.lean` (DECISIONE 18).
2. Def. I.1.6(ii) applied to the factor `#w#` requires `M(#, #) ≠ ∅` for
   every nonempty compatible `w`, and no run reads that cell. This is now
   the hypothesis `hsharp`. It is a hypothesis and not a field of
   `OPAlphabet` until the question is settled (DECISIONE 19).

Former statement, kept for the record (false, and still false with the
corrected `Compatible`: `Examples.accepts_compatible_false`):

```
  theorem accepts_compatible {Q : Type} (A : OPA α Q) {w : List α} :
      Accepts A w → Compatible A.G w
```
-/

/-! +++++ ### Revision of 2026-10-09: `# ≐ #` in the alphabet (DECISIONE 25)

`M(#, #) = ≐` is now a field of `OPAlphabet`, so the hypothesis on that
cell is redundant and is dropped. The statement reads again as it was first
written; it was false then because an alphabet could have `M(#, #) = ∅`,
and `Examples.accepts_compatible_false` now says so about
`Examples.OPAlphabetV1`. DECISIONE 19 is superseded.

Former statement, with the hypothesis (true, and proved in that form):

```
  theorem accepts_compatible {Q : Type} (A : OPA α Q) (hsharp : (A.G.M none none).isSome)
      {w : List α} : Accepts A w → Compatible A.G w
```
-/

/-- an OPA "selects a subset of the universe of the strings compatible with `M`"
(sec. I.2). good first target: only uses the defs, and validates them

+++++ no hypothesis on `M(#, #)` any more: the cell is a field of `OPAlphabet`
+++++ (DECISIONE 25). An OPA "selects an appropriate subset within the universe of
+++++ strings compatible with `M`" (paper:622-623), proved through the forcing
+++++ lemma (`forcing`, OPL/Forcing.lean): a run that reaches acceptance, started on
+++++ the body of a chain, has to reduce that body first. -/
-- w ∈ L(A)   ⟹   w compatible with M
theorem accepts_compatible {Q : Type} (A : OPA α Q) {w : List α} :
    Accepts A w → Compatible A.G w :=
  compatible_of_accepts  -- proved in Forcing.lean

/-! ## Statement I.1.1 — boolean algebra -/

/-! ++ ### Revision of 2026-10-06 (session 3d): finiteness

`IsOPL` now asks for finitely many states (DECISIONE 7, revised), so the
statements below are no longer vacuous. With finitely many states, three of
them need a **finite alphabet** as well (DECISIONE 22): `opl_inter`,
`opl_union` and `opl_hom`. Each moves a language to a matrix larger than
the one of its automaton, and that step (Statement II.3.1) uses
`O(|Σ|²·s)` states. Over an infinite alphabet they are false:
`Counterexamples.opl_inter_infinite_false`, `opl_union_infinite_false`,
`opl_hom_infinite_false`. `opl_compl` and `opl_compl_total` keep the same
matrix and do not need it.

Refinement (session 4, recorded in session 5): the above is about the
statements as written here, over the exact matrix `unionM Γ₁ Γ₂`. The paper
asks for an OPM "contained in M₁ ∪ M₂" (paper:552-553). In that form the
intersection needs no finite alphabet: see `isOPL_inter_meet`.

Former statements of the three (without `[Finite α]`, `[Finite β]`):

```
  theorem opl_inter {Γ₁ Γ₂ : OPAlphabet α} (hc : Γ₁.Compatible Γ₂)
      {L₁ L₂ : Language α} (h₁ : IsOPL Γ₁ L₁) (h₂ : IsOPL Γ₂ L₂) :
      IsOPL (unionM Γ₁ Γ₂) (L₁ ⊓ L₂)

  theorem opl_union {Γ₁ Γ₂ : OPAlphabet α} (hc : Γ₁.Compatible Γ₂)
      {L₁ L₂ : Language α} (h₁ : IsOPL Γ₁ L₁) (h₂ : IsOPL Γ₂ L₂) :
      IsOPL (unionM Γ₁ Γ₂) (L₁ + L₂)

  theorem opl_hom {Γ : OPAlphabet α} {Γ' : OPAlphabet β} (f : α → β)
      (hpres : ∀ a b r, Γ.M (some a) (some b) = some r →
        Γ'.M (some (f a)) (some (f b)) = some r)
      {L : Language α} (h : IsOPL Γ L) :
      IsOPL Γ' (Language.map f L)
```
-/

/-- ++ The intersection of the two matrices is contained in their union. -/
-- M₁ ∩ M₂ ⊆ M₁ ∪ M₂
theorem meetM_sub_unionM (Γ₁ Γ₂ : OPAlphabet α) : (meetM Γ₁ Γ₂).Sub (unionM Γ₁ Γ₂) := by
  intro a b r h
  simp [unionM, (meetM_eq_some.mp h).1]  -- the cell is in M₁ (and in M₂), so the union has it

/-- closure under intersection (product construction)

++ Proved in two steps (session 4). The product automaton recognizes
`L₁ ⊓ L₂` over the *intersection* of the matrices (`isOPL_inter_meet`, any
alphabet); Statement II.3.1 then moves it to the union (`isOPL_of_sub`,
finite alphabet).

**The form faithful to the paper is `isOPL_inter_meet`** (OPL/Product.lean),
not this one. Statement I.1.1 says "an OPL whose OPM is contained in
M₁ ∪ M₂" (paper:552-553), and `meetM Γ₁ Γ₂` is such a matrix
(`meetM_sub_unionM`). This statement asks for the matrix `unionM Γ₁ Γ₂`
itself, which is more, and it is the only reason for `[Finite α]` here. -/
-- L₁ OPL over M₁, L₂ OPL over M₂, compatible   ⟹   L₁ ∩ L₂ OPL over M₁ ∪ M₂   (Σ finite)
theorem opl_inter [Finite α] {Γ₁ Γ₂ : OPAlphabet α} (hc : Γ₁.Compatible Γ₂)
    {L₁ L₂ : Language α} (h₁ : IsOPL Γ₁ L₁) (h₂ : IsOPL Γ₂ L₂) :
    IsOPL (unionM Γ₁ Γ₂) (L₁ ⊓ L₂) :=
  -- product over M₁ ∩ M₂, then extend
  isOPL_of_sub (meetM_sub_unionM Γ₁ Γ₂) (isOPL_inter_meet hc h₁ h₂)

/-- ++ The first matrix is contained in the union. -/
-- M₁ ⊆ M₁ ∪ M₂
theorem sub_unionM_left (Γ₁ Γ₂ : OPAlphabet α) : Γ₁.Sub (unionM Γ₁ Γ₂) := by
  intro a b r h
  simp [unionM, h]  -- the union takes the cell of M₁

/-- ++ The second matrix is contained in the union, when the two are
compatible. Without compatibility it is not: `unionM` takes `Γ₁` where both
are defined (DECISIONE 14). -/
-- M₁, M₂ compatible   ⟹   M₂ ⊆ M₁ ∪ M₂
theorem sub_unionM_right {Γ₁ Γ₂ : OPAlphabet α} (hc : Γ₁.Compatible Γ₂) :
    Γ₂.Sub (unionM Γ₁ Γ₂) := by
  intro a b r h
  -- M₁(a, b) = ∅: the union takes M₂(a, b);  otherwise the two cells are equal
  rcases h₁ : Γ₁.M a b with _ | r₁
  · simp [unionM, h₁, h]  -- M₁(a, b) = ∅
  · simp [unionM, h₁, hc a b r₁ r h₁ h]  -- M₁(a, b) = r₁:  r₁ = r by compatibility

/-- closure under union

firstly, isOPL_of_sub syas that an OPL over a matrix is an OPL over any larger matrix.
apply to sub_unionM_left it gives a proof that L₁ is a proof that L₁ is an OPL over the union of the two matrices.
finally, isOPL_union_same says that the disjoint union of the two automata recognizes L₁ + L₂ over the union of the two matrices.
 -/
-- L₁ OPL over M₁, L₂ OPL over M₂, compatible   ⟹   L₁ ∪ L₂ OPL over M₁ ∪ M₂   (Σ finite)
theorem opl_union [Finite α] {Γ₁ Γ₂ : OPAlphabet α} (hc : Γ₁.Compatible Γ₂)
    {L₁ L₂ : Language α} (h₁ : IsOPL Γ₁ L₁) (h₂ : IsOPL Γ₂ L₂) : /- h₁ dimostra che L₁ è un OPL -/
    IsOPL (unionM Γ₁ Γ₂) (L₁ + L₂) :=
  -- extend both to M₁ ∪ M₂, then take the sum
  isOPL_union_same (isOPL_of_sub (sub_unionM_left Γ₁ Γ₂) h₁)
    (isOPL_of_sub (sub_unionM_right hc) h₂)

/-! The universe of the complement, `maxLang Γ`, is itself an OPL over `Γ`:
`isOPL_maxLang` (OPL/MaxLang.lean). The statement below needs, in addition
to the determinization, that a deterministic automaton reads every
compatible word to the end: `steps_of_compatible`, in the same file. -/

/-- closure under complement, within the compatible words. In the paper it
follows from the determinization (Theorem I.2.4).

Proof: determinize (`detOPA`), then exchange final and non-final states
(`complOPA`, `accepts_complOPA` in OPL/Complement.lean). No hypothesis on
the alphabet. -/
-- L OPL over M   ⟹   L^max(M) ∖ L OPL over M
theorem opl_compl {Γ : OPAlphabet α} {L : Language α} (h : IsOPL Γ L) :
    IsOPL Γ (Lcompl Γ L) := by
  obtain ⟨Q, _, A, hG, hA⟩ := h  -- A: an OPA for L, with finitely many states
  subst hG  -- M is the matrix of A
  -- the automaton: determinize A, then exchange the final states
  refine ⟨DetState Q, inferInstance, complOPA (detOPA A), rfl, fun w => ?_⟩
  -- it accepts w  ⟺  w compatible and w ∉ L(Ã)  ⟺  w compatible and w ∉ L
  rw [accepts_complOPA (detOPA_deterministic A), detOPA_equiv, ← hA]
  exact Language.mem_sub _ _ _  -- which is w ∈ L^max ∖ L

/-- if the matrix is total, the absolute complement is an OPL.

Over a total matrix every word is compatible (`compatible_of_total`), so
the complement within the compatible words is the complement. -/
-- M total,  L OPL over M   ⟹   Σ* ∖ L OPL over M
theorem opl_compl_total {Γ : OPAlphabet α} (ht : Γ.Total)
    {L : Language α} (h : IsOPL Γ L) :
    IsOPL Γ Lᶜ := by
  have hL : Lᶜ = Lcompl Γ L := by  -- here Σ* ∖ L = L^max ∖ L
    ext w  -- word by word
    -- w ∉ L: w is compatible because M is total
    exact ⟨fun hw => (Language.mem_sub _ _ _).mpr ⟨compatible_of_total ht w, hw⟩,
      fun hw => ((Language.mem_sub _ _ _).mp hw).2⟩  -- w ∈ L^max ∖ L: in particular w ∉ L
  rw [hL]
  exact opl_compl h  -- the theorem above

end OPL
