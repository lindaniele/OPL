/-
  OPL/Determinization.lean

  Sec. I.2.2: the construction of the equivalent deterministic automaton Ã
  and the two lemmas its correctness rests on.

  References: Theorem I.2.4, Lemmas I.2.5 and I.2.6.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Basic.Finite.Prod
import OPL.RunSupport

namespace OPL

variable {α : Type} {Q : Type}

/-! ## The construction of Ã (Theorem I.2.4)

The states of `Ã` are *sets of pairs* of states of `A`: the first component
simulates `A`, the second remembers the state from which the current push
was made, and shifts carry it along. The symbol `⊤` of the paper (bottom of
the computation) is `none : Option Q`.

DECISIONE 8 — the construction is defined, not only asserted to exist.
Theorem I.2.4 could be stated as "there is an equivalent deterministic OPA".
Defining `detOPA` makes Lemmas I.2.5 and I.2.6 expressible: they speak of
`Ã`, not of an arbitrary automaton. -/

/-- State of `Ã`: a set of pairs `(state, origin)`, with `none` for the
symbol `⊤` of the paper. -/
-- a state of Ã: a set of pairs (q, p), with p ∈ Q ∪ {⊤};  ⊤ is none
abbrev DetState (Q : Type) : Type := Set (Q × Option Q)

/-- The deterministic automaton `Ã` of `A` (Theorem I.2.4). -/
-- q: where A can be;  p: the state of A before the current push (⊤ if there is none)
def detOPA (A : OPA α Q) : OPA α (DetState Q) where
  G := A.G  -- the same matrix
  I := {K | K = {x | x.1 ∈ A.I ∧ x.2 = none}}  -- K₀ = { (q, ⊤) : q ∈ I }
  F := {K | ∃ q, (q, none) ∈ K ∧ q ∈ A.F}  -- K is final  ⟺  (q, ⊤) ∈ K for some q ∈ F
  -- δ̃_push(K, a) = { (q', q) : (q, p) ∈ K, q' ∈ δ_push(q, a) }
  push := fun K a K' =>
    K' = {x | ∃ q p, x.2 = some q ∧ (q, p) ∈ K ∧ A.push q a x.1}
  -- δ̃_shift(K, a) = { (q', p) : (q, p) ∈ K, q' ∈ δ_shift(q, a) }
  shift := fun K a K' =>
    K' = {x | ∃ q, (q, x.2) ∈ K ∧ A.shift q a x.1}
  -- δ̃_pop(K₁, K₂) = { (q', p) : (r, q) ∈ K₁, (q, p) ∈ K₂, q' ∈ δ_pop(r, q) }
  pop := fun K₁ K₂ K' =>
    K' = {x | ∃ r q, (r, some q) ∈ K₁ ∧ (q, x.2) ∈ K₂ ∧ A.pop r q x.1}

/-- `Ã` is deterministic. -/
-- I, push, shift and pop of Ã are given by an equation K' = …, so there is exactly one K'
theorem detOPA_deterministic (A : OPA α Q) : Deterministic (detOPA A) where
  init := ⟨_, rfl, fun _ h => h⟩
  det_push := fun _ _ => ⟨_, rfl, fun _ h => h⟩
  det_shift := fun _ _ => ⟨_, rfl, fun _ h => h⟩
  det_pop := fun _ _ => ⟨_, rfl, fun _ h => h⟩

/-- `Ã` has the same OP alphabet as `A`. -/
theorem detOPA_alphabet (A : OPA α Q) : (detOPA A).G = A.G := rfl

/-! ## The two lemmas that transport supports -/

/-! The two lemmas are stated over `ChainSupport`, as in the paper ("let y be
the body of a chain with support…", paper:1138-1140, paper:1221-1223), with
the same shape and depth on both sides. `p` ranges over `Option Q`: the paper
says `p ∈ Q` but applies the lemmas with `p = ⊤` (paper:1302, paper:1306). -/

/-! ### Proofs

Both lemmas follow the support along its structure, by structural
recursion on the three mutually defined relations. The support built on the
other side has the same shape, on the same body, so nothing has to be
decomposed. The precedence premises `a ⋖ a₁`, `aᵢ ≐ aᵢ₊₁`, `aₙ ⋗ b` are
reused as they are, because `(detOPA A).G` is `A.G` by definition. The
transitions of `Ã` are equalities `K' = {x | …}`: going forward they hold by
`rfl`, going backward they are rewritten into the membership they define,
which is what the paper calls Remarks (i)-(iii) (paper:1224-1239).

Neither lemma uses any property of the matrix, of the alphabet or of the
set of states. -/

mutual
/-- Lemma I.2.5, on the three relations at once. -/
-- q ↝ q' support of a[y]b in A,  (q, p) ∈ K   ⟹   K ↝ K' support in Ã with (q', p) ∈ K'
theorem ChainSupport.det {A : OPA α Q} {d a q y q' b} :
    ChainSupport A d a q y q' b → ∀ (p : Option Q) (K : DetState Q), (q, p) ∈ K →
      ∃ K', ChainSupport (detOPA A) d a K y K' b ∧ (q', p) ∈ K'
  -- the support: x₀ (h₀), push of c (hpush), inner part (hin), pop (hpop)
  | @ChainSupport.intro _ _ _ _ _ _ _ q₀' c _ _ _ qn _ _ h₀ hlt hpush hin hpop, p, K, hK => by
    obtain ⟨K₀, h₀', hK₀⟩ := h₀.det p K hK  -- K₀: after x₀, with (q₀', p) ∈ K₀
    -- push c: the pair (q₁, q₀') is in the new set;  hin, with second component q₀', leads to Kn
    obtain ⟨Kn, hin', hKn⟩ := hin.det (some q₀')
      {x | ∃ q p, x.2 = some q ∧ (q, p) ∈ K₀ ∧ A.push q c x.1} ⟨q₀', p, rfl, hK₀, hpush⟩
    -- pop: the pair (q', p), since (qn, q₀') ∈ Kn and (q₀', p) ∈ K₀
    exact ⟨{x | ∃ r q, (r, some q) ∈ Kn ∧ (q, x.2) ∈ K₀ ∧ A.pop r q x.1},
      -- the support in Ã, with the same precedences; its transitions hold by definition (rfl)
      .intro h₀' hlt rfl hin' rfl, qn, q₀', hKn, hK₀, hpop⟩
-- the same for a sub-body x, empty or with its own support
theorem ChainSubRun.det {A : OPA α Q} {d a q x q' b} :
    ChainSubRun A d a q x q' b → ∀ (p : Option Q) (K : DetState Q), (q, p) ∈ K →
      ∃ K', ChainSubRun (detOPA A) d a K x K' b ∧ (q', p) ∈ K'
  | .empty, _, K, hK => ⟨K, .empty, hK⟩  -- empty sub-body: K' = K
  -- otherwise, from the support of x
  | .chain h, p, K, hK => by
    obtain ⟨K', h', hK'⟩ := h.det p K hK
    exact ⟨K', .chain h', hK'⟩
/-- The second component of the pairs is carried through shifts and
sub-bodies: it is the state that pushed the current backbone. -/
-- the same for the inner part:  (q, p) ∈ K   ⟹   (r, p) ∈ K',  with the same p
theorem ChainInner.det {A : OPA α Q} {d c q xs cs r b} :
    ChainInner A d c q xs cs r b → ∀ (p : Option Q) (K : DetState Q), (q, p) ∈ K →
      ∃ K', ChainInner (detOPA A) d c K xs cs K' b ∧ (r, p) ∈ K'
  -- only the last sub-body is left
  | .last h hgt, p, K, hK => by
    obtain ⟨K', h', hK'⟩ := h.det p K hK
    exact ⟨K', .last h' hgt, hK'⟩
  -- x between c and c' (h), shift of c' (hs), then the rest (hin)
  | @ChainInner.cons _ _ _ _ _ _ _ q' c' _ _ _ _ _ h heq hs hin, p, K, hK => by
    obtain ⟨K₁, h', hK₁⟩ := h.det p K hK  -- K₁: after x, with (q', p) ∈ K₁
    -- shift c': the second component p is kept;  the rest leads to K₃
    obtain ⟨K₃, hin', hK₃⟩ := hin.det p
      {x | ∃ q, (q, x.2) ∈ K₁ ∧ A.shift q c' x.1} ⟨q', hK₁, hs⟩
    exact ⟨K₃, .cons h' heq rfl hin', hK₃⟩  -- the support in Ã, with the same precedences
end

mutual
/-- Lemma I.2.6, on the three relations at once. -/
-- K ↝ K' support of a[y]b in Ã,  (q', p) ∈ K'   ⟹   q ↝ q' support in A for some (q, p) ∈ K
theorem ChainSupport.undet {A : OPA α Q} {d a K y K' b} :
    ChainSupport (detOPA A) d a K y K' b → ∀ (q' : Q) (p : Option Q), (q', p) ∈ K' →
      ∃ q, (q, p) ∈ K ∧ ChainSupport A d a q y q' b
  -- the parts of the support in Ã are followed from the last to the first
  | .intro h₀ hlt hpush hin hpop, q', p, hK' => by
    -- Remark (iii): the final pop
    -- (q', p) comes from (r, q) ∈ Kn and (q, p) ∈ K₀, with q' ∈ δ_pop(r, q)
    obtain ⟨r, q, hr, hq, hpopA⟩ := hpop ▸ hK'
    -- inner part, backward: it starts from a pair (q₁, q)
    obtain ⟨q₁, hq₁, hinA⟩ := hin.undet r (some q) hr
    -- Remark (i): the push
    -- (q₁, q) comes from a pair (q₂, p₂) ∈ K₀, with q₁ ∈ δ_push(q₂, c)
    obtain ⟨q₂, p₂, he, hq₂, hpushA⟩ := hpush ▸ hq₁
    cases he  -- the second component is the state that pushed: q₂ = q
    obtain ⟨q₀, hq₀, h₀A⟩ := h₀.undet q p hq  -- x₀, backward: from (q₀, p) ∈ K
    -- the support in A, with the same precedences
    exact ⟨q₀, hq₀, .intro h₀A hlt hpushA hinA hpopA⟩
-- the same for a sub-body x, empty or with its own support
theorem ChainSubRun.undet {A : OPA α Q} {d a K x K' b} :
    ChainSubRun (detOPA A) d a K x K' b → ∀ (q' : Q) (p : Option Q), (q', p) ∈ K' →
      ∃ q, (q, p) ∈ K ∧ ChainSubRun A d a q x q' b
  | .empty, q', _, hK' => ⟨q', hK', .empty⟩  -- empty sub-body: q = q'
  -- otherwise, from the support of x
  | .chain h, q', p, hK' => by
    obtain ⟨q, hq, hA⟩ := h.undet q' p hK'
    exact ⟨q, hq, .chain hA⟩
-- the same for the inner part, with the same p
theorem ChainInner.undet {A : OPA α Q} {d c K xs cs K' b} :
    ChainInner (detOPA A) d c K xs cs K' b → ∀ (r : Q) (p : Option Q), (r, p) ∈ K' →
      ∃ q, (q, p) ∈ K ∧ ChainInner A d c q xs cs r b
  -- only the last sub-body is left
  | .last h hgt, r, p, hK' => by
    obtain ⟨q, hq, hA⟩ := h.undet r p hK'
    exact ⟨q, hq, .last hA hgt⟩
  -- x (h), shift (hs), then the rest (hin)
  | .cons h heq hs hin, r, p, hK' => by
    obtain ⟨q₂, hq₂, hinA⟩ := hin.undet r p hK'  -- the rest, backward: from (q₂, p)
    -- Remark (ii): the shift
    -- (q₂, p) comes from (q₁, p), with a shift q₂ ∈ δ_shift(q₁, c')
    obtain ⟨q₁, hq₁, hsA⟩ := hs ▸ hq₂
    obtain ⟨q, hq, hA⟩ := h.undet q₁ p hq₁  -- x, backward: from (q, p) ∈ K
    exact ⟨q, hq, .cons hA heq hsA hinA⟩
end

/-- Lemma I.2.5. If `q ↝ q'` is a chain support for `y` in `A`, then for
every `p` and every `K ∋ (q, p)` there is a chain support `K ↝ K'` for `y`
in `Ã`, with the same context, lookahead and depth, such that
`(q', p) ∈ K'`. -/
-- q ↝ q' in A,  (q, p) ∈ K   ⟹   K ↝ K' in Ã  and  (q', p) ∈ K'
theorem support_det_of_support (A : OPA α Q) {d : Nat} {a b : Option α}
    {q q' : Q} {y : List α} (hy : ChainSupport A d a q y q' b)
    (p : Option Q) (K : DetState Q) (hK : (q, p) ∈ K) :
    ∃ K', ChainSupport (detOPA A) d a K y K' b ∧ (q', p) ∈ K' :=
  hy.det p K hK

/-- Lemma I.2.6. If `K ↝ K'` is a chain support for `y` in `Ã`, then for
every `(q', p) ∈ K'` there is `q` with `(q, p) ∈ K` and a chain support
`q ↝ q'` for `y` in `A`, with the same context, lookahead and depth. -/
-- K ↝ K' in Ã,  (q', p) ∈ K'   ⟹   q ↝ q' in A  for some (q, p) ∈ K
theorem support_of_support_det (A : OPA α Q) {d : Nat} {a b : Option α}
    {K K' : DetState Q} {y : List α} (hy : ChainSupport (detOPA A) d a K y K' b)
    (q' : Q) (p : Option Q) (hK' : (q', p) ∈ K') :
    ∃ q, (q, p) ∈ K ∧ ChainSupport A d a q y q' b :=
  hy.undet q' p hK'

/-! ## Theorem I.2.4 -/

/-- Theorem I.2.4 (language): `Ã` recognizes the same language as `A`. -/
-- L(Ã) = L(A)
theorem detOPA_equiv (A : OPA α Q) (w : List α) :
    Accepts (detOPA A) w ↔ Accepts A w := by
  rcases eq_or_ne w [] with rfl | hw  -- w = ε, or w ≠ ε (hw)
  · -- the empty word: some initial state is final, on both sides
    rw [accepts_nil, accepts_nil]
    constructor
    · rintro ⟨K, rfl, q, hq, hf⟩  -- K is the initial set, and it has (q, ⊤) with q ∈ F
      exact ⟨q, hq.1, hf⟩  -- then q ∈ I too
    · rintro ⟨q, hi, hf⟩  -- q is both initial and final
      exact ⟨_, rfl, q, ⟨hi, rfl⟩, hf⟩  -- then (q, ⊤) is in the initial set, which is final
  · -- a nonempty word: runs are chain supports, and these are transported
    -- both sides:  I ∋ qi ↝ qf ∈ F  support of #[w]#
    rw [accepts_iff_chainSupport _ hw, accepts_iff_chainSupport _ hw]
    constructor
    -- ⟹ : K ↝ K' in Ã, with K initial and (qf, ⊤) ∈ K', qf ∈ F
    · rintro ⟨K, K', rfl, ⟨qf, hqf, hf⟩, d, h⟩
      obtain ⟨q, hq, hA⟩ := h.undet qf none hqf  -- Lemma I.2.6: q ↝ qf in A, with (q, ⊤) ∈ K
      exact ⟨q, qf, hq.1, hf, d, hA⟩  -- K is initial, so q ∈ I
    -- ⟸ : qi ↝ qf in A
    · rintro ⟨qi, qf, hi, hf, d, h⟩
      -- Lemma I.2.5: K₀ ↝ K' in Ã
      obtain ⟨K', h', hK'⟩ := h.det none {x | x.1 ∈ A.I ∧ x.2 = none} ⟨hi, rfl⟩
      exact ⟨_, K', rfl, ⟨qf, hK', hf⟩, d, h'⟩  -- (qf, ⊤) ∈ K', so K' is final

/-- Theorem I.2.4 (size): from `s` states, an equivalent deterministic
automaton with `2^(s·(s+1))` states, that is `2^O(s²)`.

DECISIONE 9 — states are counted only here. `Q` carries a `Fintype` instance
and the size is `Fintype.card`. The count is exact: the states of `Ã` are
`DetState Q = Set (Q × Option Q)`, which has `2 ^ (card Q * (card Q + 1))`
elements. -/
-- s states   ⟹   an equivalent deterministic OPA with 2^(s(s+1)) states
theorem detOPA_card {Q : Type} [Fintype Q] (A : OPA α Q) :
    ∃ (Q' : Type) (_inst : Fintype Q') (A' : OPA α Q'),
      Fintype.card Q' = 2 ^ (Fintype.card Q * (Fintype.card Q + 1)) ∧
      A'.G = A.G ∧ Deterministic A' ∧ ∀ w, Accepts A' w ↔ Accepts A w :=
  -- the states of `Ã` are all the subsets of `Q × (Q ∪ {⊤})`
  ⟨DetState Q, inferInstance, detOPA A,
    -- |2^X| = 2^|X|  and  |Q × (Q ∪ {⊤})| = s(s+1)
    by rw [Fintype.card_set, Fintype.card_prod, Fintype.card_option],
    rfl, detOPA_deterministic A, detOPA_equiv A⟩

/-- Corollary of Theorem I.2.4: every OPL is recognized by a deterministic
OPA with finitely many states. -/
-- L OPL   ⟹   L = L(A) with A deterministic and finitely many states
theorem opl_deterministic (G : OPAlphabet α) (L : Language α) (h : IsOPL G L) :
    ∃ (Q' : Type) (_ : Finite Q') (A : OPA α Q'),
      A.G = G ∧ Deterministic A ∧ ∀ w, w ∈ L ↔ Accepts A w := by
  obtain ⟨Q, hfin, A, hG, hA⟩ := h  -- A: an OPA for L, with finitely many states
  -- Ã is deterministic, has finitely many states (sets of pairs), and L(Ã) = L(A) = L
  exact ⟨DetState Q, inferInstance, detOPA A, hG, detOPA_deterministic A,
    fun w => (hA w).trans (detOPA_equiv A w).symm⟩

end OPL
