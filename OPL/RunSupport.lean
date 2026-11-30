/-
  OPL/RunSupport.lean

  Runs and chain supports: the paper's claim that "the chains fully
  determine the structure of the computation" (paper:834-838), in the
  corrected form of DECISIONE 17.

  Main result: `stepsAbove_iff_chainSupport`. A relative run from an
  empty relative stack back to an empty one, consuming a nonempty `x`,
  exists iff there is a chain support for `x` in the same context, with
  the current lookahead as right delimiter.

  The two directions are proved differently.
  * Support ⇒ run: structural induction on the support, i.e. on depth.
    The sub-runs for the sub-bodies are placed on the stack by the
    locality lemma `StepsAbove.lift`.
  * Run ⇒ support: induction on the run, step by step, with an invariant
    (`RunInv`) that reads the stack as a sequence of open chains. Depth is
    not available from a run: it is an output of the construction, and it
    is not the maximal stack height either.
-/
import OPL.Locality

namespace OPL

variable {α Q : Type}

/-! ## Depth is a bound -/

mutual
-- support of depth ≤ d   ⟹   support of depth ≤ d + 1   (also for the two auxiliary relations)
theorem ChainSupport.succ {A : OPA α Q} {d a q x p b} :
    ChainSupport A d a q x p b → ChainSupport A (d + 1) a q x p b
  -- the same support, every part with the larger bound
  | .intro h₀ hlt hpush hin hpop => .intro h₀.succ hlt hpush hin.succ hpop
theorem ChainSubRun.succ {A : OPA α Q} {d a q x p b} :
    ChainSubRun A d a q x p b → ChainSubRun A (d + 1) a q x p b
  | .empty => .empty
  | .chain h => .chain h.succ
theorem ChainInner.succ {A : OPA α Q} {d c q xs cs r b} :
    ChainInner A d c q xs cs r b → ChainInner A (d + 1) c q xs cs r b
  | .last h hgt => .last h.succ hgt
  | .cons h heq hs hin => .cons h.succ heq hs hin.succ
end

-- depth ≤ d  and  d ≤ e   ⟹   depth ≤ e
theorem ChainSubRun.mono {A : OPA α Q} {d e a q x p b}
    (h : ChainSubRun A d a q x p b) (hde : d ≤ e) : ChainSubRun A e a q x p b := by
  -- induction on e ≥ d:  e = d, then one more each time
  induction hde with
  | refl => exact h
  | step _ ih => exact ih.succ

/-! ## A chain support is a support

Forgetting the precedence premises gives back the transition-only
`Support` of `Automaton.lean`, with the same shape and depth. The converse
fails (`Examples.accepts_iff_support_false`). -/

mutual
-- forget the matrix: support for a chain  ⟹  support
theorem ChainSupport.toSupport {A : OPA α Q} {d a q x p b} :
    ChainSupport A d a q x p b → Support A d q x p
  -- keep the transitions, drop the precedence premises
  | .intro h₀ _ hpush hin hpop => .intro h₀.toSubRun hpush hin.toInner hpop
theorem ChainSubRun.toSubRun {A : OPA α Q} {d a q x p b} :
    ChainSubRun A d a q x p b → SubRun A d q x p
  | .empty => .empty
  | .chain h => .chain h.toSupport
theorem ChainInner.toInner {A : OPA α Q} {d c q xs cs r b} :
    ChainInner A d c q xs cs r b → Inner A d q xs cs r
  | .last h _ => .last h.toSubRun
  | .cons h _ hs hin => .cons h.toSubRun hs hin.toInner
end

/-! ## A chain support is a chain, up to its outermost closing cell

What a chain support certifies about the matrix (DECISIONE 17): its body is
a skeleton `a ⋖ a₁ ≐ … ≐ aₙ ⋗ b` whose nonempty sub-bodies are chains in
the full sense of `ChainD` (`ChainSupport.skeleton`). This is word for word
the premise of Def. I.1.6(ii) (paper:478-480). If the outermost cell
`M(a, b)` is also defined, the body is a chain (`ChainSupport.toChainD`).
The sub-bodies need no such extra hypothesis, because the backbone relation
of the enclosing level defines their closing cell. -/

mutual
-- support for a chain a[x]b  and  M(a, b) ≠ ∅   ⟹   a[x]b is a chain of depth ≤ d
theorem ChainSupport.toChainD {A : OPA α Q} {d a q x p b} :
    ChainSupport A d a q x p b → (A.G.M a b).isSome → ChainD A.G d a x b
  | @ChainSupport.intro _ _ _ _ _ _ x₀ _ c _ xs cs _ _ _ h₀ hlt _ hin _, hab => by
    -- from the inner part:  a₁ ≐ … ≐ l,  l ⋗ b,  and the sub-bodies are chains
    obtain ⟨l, hrun, hgt, hlen, hsub⟩ := hin.toChain
    -- backbone a ⋖ c ≐ … ≐ l ⋗ b, sub-bodies x₀ :: xs;  hab is M(a, b) ≠ ∅
    refine ChainD.composed (as := c :: cs) (xs := x₀ :: xs) ⟨c, l, hrun, hlt, hgt, hab⟩
      (by simp [hlen]) ?_
    -- sub-body number i:  x₀ if i = 0, otherwise one of the inner part
    intro i hi hne
    cases i with
    -- x₀ sits between a and c, and its closing cell is a ⋖ c
    | zero => simpa [borders] using h₀.toChainD hne (by simp [hlt])
    -- xᵢ with i > 0: from the inner part
    | succ j => simpa [borders] using hsub j (by simpa using hi) (by simpa using hne)
-- the same for a nonempty sub-body
theorem ChainSubRun.toChainD {A : OPA α Q} {d a q x p b} :
    ChainSubRun A d a q x p b → x ≠ [] → (A.G.M a b).isSome → ChainD A.G d a x b
  | .empty, hne, _ => absurd rfl hne  -- impossible: x is not empty
  | .chain h, _, hab => h.toChainD hab  -- x has its own support
/-- The inner part of a chain support: the backbone `c ≐ … ≐ l` with
`l ⋗ b`, and each nonempty sub-body a chain between its two borders. -/
theorem ChainInner.toChain {A : OPA α Q} {d c q xs cs r b} :
    ChainInner A d c q xs cs r b →
      ∃ l, EqRun A.G c (c :: cs) l ∧ A.G.M (some l) b = some .gt ∧
        xs.length = cs.length + 1 ∧
        ∀ i (h : i < xs.length), xs[i] ≠ [] →
          ChainD A.G d ((borders (some c) cs b).getD i none) xs[i]
            ((borders (some c) cs b).getD (i + 1) none)
  -- one sub-body x between c and b, and its closing cell is c ⋗ b
  | .last h hgt => ⟨c, EqRun.single c, hgt, rfl, fun i hi hne => by
      obtain rfl : i = 0 := by simpa using hi  -- the only index is 0
      simpa [borders] using h.toChainD hne (by simp [hgt])⟩
  -- x between c and c' (closing cell c ≐ c'), the rest by recursion
  | .cons h heq _ hin => by
      obtain ⟨l, hrun, hgt, hlen, hsub⟩ := hin.toChain  -- the rest of the inner part
      -- the new backbone is c ≐ c' … l
      refine ⟨l, EqRun.cons heq hrun, hgt, by simp [hlen], fun i hi hne => ?_⟩
      cases i with
      | zero => simpa [borders] using h.toChainD hne (by simp [heq])  -- the first sub-body
      -- the others, with the index moved by one
      | succ j => simpa [borders] using hsub j (by simpa using hi) (by simpa using hne)
end

/-- The body of a chain support satisfies the premise of Def. I.1.6(ii):
it is a skeleton `a ⋖ a₁ ≐ … ≐ aₙ ⋗ b` interleaved with sub-bodies, each of
which is empty or a chain between its borders. Together with
`stepsAbove_iff_chainSupport`, this is what a run certifies about the
matrix; the outermost cell `M(a, b)` is exactly what it does not certify. -/
-- x = x₀ a₁ x₁ … aₙ xₙ,  a ⋖ a₁ ≐ … ≐ aₙ ⋗ b,  each xᵢ empty or a chain aᵢ[xᵢ]aᵢ₊₁
theorem ChainSupport.skeleton {A : OPA α Q} {d a q x p b} (h : ChainSupport A d a q x p b) :
    ∃ (as : List α) (xs : List (List α)), x = weave xs as ∧ xs.length = as.length + 1 ∧
      SimpleSkeleton A.G a as b ∧
      ∀ i (hi : i < xs.length), xs[i] ≠ [] →
        IsChain A.G ((borders a as b).getD i none) xs[i] ((borders a as b).getD (i + 1) none) :=
  match h with
  | @ChainSupport.intro _ _ _ d' _ _ x₀ _ c _ xs cs _ _ _ h₀ hlt _ hin _ => by
    obtain ⟨l, hrun, hgt, hlen, hsub⟩ := hin.toChain  -- from the inner part, as above
    -- backbone c :: cs, sub-bodies x₀ :: xs;  each nonempty xᵢ is left to prove a chain
    refine ⟨c :: cs, x₀ :: xs, rfl, by simp [hlen], ⟨c, l, hrun, hlt, hgt⟩, ?_⟩
    intro i hi hne
    cases i with
    -- x₀, between a and c
    | zero => exact ⟨d', by simpa [borders] using h₀.toChainD hne (by simp [hlt])⟩
    -- xᵢ with i > 0
    | succ j => exact ⟨d', by simpa [borders] using hsub j (by simpa using hi) (by simpa using hne)⟩

/-! ## Support ⇒ run -/

mutual
/-- A chain support yields a relative run over its body, for any rest of
the input whose first symbol is the lookahead. -/
-- support q ↝ p for x in context a, lookahead next(y)   ⟹   ⟨⊥, q, xy⟩ ⊢* ⟨⊥, p, y⟩ over a
theorem ChainSupport.stepsAbove {A : OPA α Q} {d a q x p b} :
    ChainSupport A d a q x p b → ∀ y, nextSymbol y = b →
      StepsAbove A a ⟨[], q, x ++ y⟩ ⟨[], p, y⟩
  -- reduce x₀, push a₁, run the inner part, pop
  | @ChainSupport.intro _ _ _ _ _ _ x₀ q₀' c q₁ xs cs qn _ _ h₀ hlt hpush hin hpop, y, hy => by
    -- hrun: run over the inner part, up to some c' with c' ⋗ next(y)
    obtain ⟨c', hgt, hrun⟩ := hin.stepsAbove a q₀' y hy
    -- the input is  x₀ · c · (the rest)
    have e : (x₀ ++ c :: weave xs cs) ++ y = x₀ ++ c :: (weave xs cs ++ y) := by simp
    rw [e]
    -- run over x₀, then push c
    refine (h₀.stepsAbove _ rfl).trans (Relation.ReflTransGen.head (StepAbove.push hlt hpush) ?_)
    -- then the inner part, then pop c'
    exact hrun.tail (StepAbove.pop (by rw [hy]; exact hgt) hpop)
-- the same for a sub-body; nothing to do if it is empty
theorem ChainSubRun.stepsAbove {A : OPA α Q} {d a q x p b} :
    ChainSubRun A d a q x p b → ∀ y, nextSymbol y = b →
      StepsAbove A a ⟨[], q, x ++ y⟩ ⟨[], p, y⟩
  | .empty, _, _ => Relation.ReflTransGen.refl  -- empty sub-body: no move
  | .chain h, y, hy => h.stepsAbove y hy  -- otherwise the run of its support
/-- The inner part of a chain support runs on top of the pushed backbone
symbol, whatever lies below; it ends on the last backbone symbol, which
takes precedence over the lookahead. -/
-- ⟨[c,p₀], q, x₁ a₂ … aₙ xₙ y⟩ ⊢* ⟨[c',p₀], r, y⟩,  with c' ⋗ next(y)
theorem ChainInner.stepsAbove {A : OPA α Q} {d c q xs cs r b} :
    ChainInner A d c q xs cs r b → ∀ (a : Option α) (p₀ : Q) y, nextSymbol y = b →
      ∃ c', A.G.M (some c') b = some .gt ∧
        StepsAbove A a ⟨[(c, p₀)], q, weave xs cs ++ y⟩ ⟨[(c', p₀)], r, y⟩
  -- last sub-body: run it on top of [c,p₀]
  | .last h hgt, a, p₀, y, hy =>
    -- x runs over the top symbol c, so it can be lifted on top of [c,p₀]
    ⟨c, hgt, StepsAbove.lift (a := a) (B := [(c, p₀)]) (h.stepsAbove y hy)⟩
  -- run x on top of [c,p₀], shift c', go on
  | @ChainInner.cons _ _ _ _ _ _ x q' c' q'' xs' cs' _ _ h heq hs hin, a, p₀, y, hy => by
    -- hrun: run over the rest, up to some c'' with c'' ⋗ next(y)
    obtain ⟨c'', hgt, hrun⟩ := hin.stepsAbove a p₀ y hy
    -- the input is  x · c' · (the rest)
    have e : weave (x :: xs') (c' :: cs') ++ y = x ++ c' :: (weave xs' cs' ++ y) := by
      simp [weave]
    refine ⟨c'', hgt, ?_⟩  -- it ends on c'';  the run is left to build
    rw [e]
    -- run over x, lifted on top of [c,p₀]
    refine (StepsAbove.lift (a := a) (B := [(c, p₀)]) (h.stepsAbove _ rfl)).trans ?_
    exact Relation.ReflTransGen.head (StepAbove.shift heq hs) hrun  -- shift c', then the rest
end

/-! ## Run ⇒ support

A configuration reached by a relative run from `⟨[], q₀, v⟩` is described
bottom-up. Each stack element `(c, p)` is the backbone of an open chain:
its sub-body `x₀` was completed in state `p`, its first backbone symbol `f`
was pushed, and some backbone steps (completed sub-body, shift) were read
up to the current backbone symbol `c`. Above the top element, the input
read since then is a completed sub-body that closes on the current
lookahead. A pop closes the top chain and turns it into a completed
sub-body of the chain below. -/

/-- The backbone of an open chain: from the first backbone symbol `c` in
state `q`, reading `β` (completed sub-bodies, each followed by the next,
shifted, backbone symbol), the current backbone symbol is `c''` and the
state is `r`. -/
inductive Backbone (A : OPA α Q) (d : Nat) : α → Q → List α → α → Q → Prop
  -- nothing read yet: still on c
  | nil {c q} : Backbone A d c q [] c q
  -- reduce x, c ≐ c', shift c', go on from c'
  | cons {c q x q' c' q'' β c'' r} :
      ChainSubRun A d (some c) q x q' (some c') →
      A.G.M (some c) (some c') = some .eq →
      A.shift q' c' q'' →
      Backbone A d c' q'' β c'' r →
      Backbone A d c q (x ++ c' :: β) c'' r

/-- `Frames A d a q z T t`: from state `q` over context `a`, reading `z`
builds the stack `T` of open chains, and the region above the top frame
starts in state `t`. -/
inductive Frames (A : OPA α Q) (d : Nat) (a : Option α) (q : Q) :
    List α → Stack α Q → Q → Prop
  -- empty stack: nothing read
  | nil : Frames A d a q [] [] q
  -- one more open chain on T:  x₀ is reduced to state p,  top(T) ⋖ f,  push f,
  -- then the backbone goes from f to c;  the new stack is T[c,p]
  | cons {z T t x₀ p f t₀ β c t'} :
      Frames A d a q z T t →
      ChainSubRun A d (topSymbolAbove a T) t x₀ p (some f) →
      A.G.M (topSymbolAbove a T) (some f) = some .lt →
      A.push p f t₀ →
      Backbone A d f t₀ β c t' →
      Frames A d a q (z ++ x₀ ++ f :: β) ((c, p) :: T) t'

-- depth ≤ d  ⟹  depth ≤ d + 1, for backbones and for stacks of open chains
theorem Backbone.succ {A : OPA α Q} {d c q β c' r}
    (h : Backbone A d c q β c' r) : Backbone A (d + 1) c q β c' r := by
  -- the same backbone, each sub-body with the larger bound
  induction h with
  | nil => exact .nil
  | cons hx heq hs _ ih => exact .cons hx.succ heq hs ih

theorem Frames.succ {A : OPA α Q} {d a q z T t}
    (h : Frames A d a q z T t) : Frames A (d + 1) a q z T t := by
  -- the same frames, each part with the larger bound
  induction h with
  | nil => exact .nil
  | cons _ hx hlt hp hb ih => exact .cons ih hx.succ hlt hp hb.succ

/-- A shift on the top frame extends its backbone. -/
-- backbone c … c₁,  sub-body x,  c₁ ≐ c',  shift c'   ⟹   backbone c … c₁ … c'
theorem Backbone.snoc {A : OPA α Q} {d c q β c₁ t x s c' s'}
    (h : Backbone A d c q β c₁ t) (hx : ChainSubRun A d (some c₁) t x s (some c'))
    (heq : A.G.M (some c₁) (some c') = some .eq) (hs : A.shift s c' s') :
    Backbone A d c q (β ++ x ++ [c']) c' s' := by
  -- the new step goes at the end: induction on the backbone
  induction h with
  | nil => simpa using Backbone.cons hx heq hs .nil  -- empty backbone: only the new step
  -- keep the first step, append the new one by induction
  | cons hx₁ heq₁ hs₁ _ ih => simpa using Backbone.cons hx₁ heq₁ hs₁ (ih hx heq)

/-- A pop on the top frame closes its chain: the backbone and the last
sub-body form the inner part of a chain support. -/
-- backbone c … c₁,  sub-body x,  c₁ ⋗ b   ⟹   inner part of a chain support
theorem Backbone.toInner {A : OPA α Q} {d c q β c₁ t x s b}
    (h : Backbone A d c q β c₁ t) (hx : ChainSubRun A d (some c₁) t x s b)
    (hgt : A.G.M (some c₁) b = some .gt) :
    ∃ xs cs, weave xs cs = β ++ x ∧ ChainInner A d c q xs cs s b := by
  induction h with
  | nil => exact ⟨[x], [], rfl, .last hx hgt⟩  -- the backbone is only c: one sub-body, x
  | @cons _ _ x₁ _ c' _ β' _ _ hx₁ heq₁ hs₁ _ ih =>
    obtain ⟨xs, cs, hw, hin⟩ := ih hx hgt  -- the rest of the backbone with x, by induction
    -- add the first sub-body x₁ and the shifted c'
    exact ⟨x₁ :: xs, c' :: cs, by simp [weave, hw], .cons hx₁ heq₁ hs₁ hin⟩

/-- The invariant of a relative run from `⟨[], q₀, v⟩`: the input read so
far is `z ++ x`, where `z` built the open chains on the stack and `x` is a
completed sub-body above the top one, closing on the current lookahead. -/
def RunInv (A : OPA α Q) (a : Option α) (q₀ : Q) (v : List α) (c : Config α Q) : Prop :=
  -- input read = z · x:  z built the stack, x is reduced and waits for the next symbol
  ∃ d z x t, z ++ x ++ c.input = v ∧ Frames A d a q₀ z c.stack t ∧
    ChainSubRun A d (topSymbolAbove a c.stack) t x c.state (nextSymbol c.input)

/-- Every move preserves the invariant: push opens a chain, shift extends
the backbone of the top chain, pop closes it. -/
-- RunInv(c)  and  c ⊢ c'   ⟹   RunInv(c')
theorem RunInv.step {A : OPA α Q} {a q₀ v} {c c' : Config α Q}
    (hc : RunInv A a q₀ v c) (h : StepAbove A a c c') : RunInv A a q₀ v c' := by
  -- hv: read so far = z x;  hF: z built the stack;  hR: x is reduced
  obtain ⟨d, z, x, t, hv, hF, hR⟩ := hc
  cases h with
  -- push opens a chain; the new sub-body is empty
  | push hM hpush =>
    -- new frame: x₀ = x, and its first backbone symbol is the pushed letter
    exact ⟨d, _, [], _, by simpa using hv, .cons hF hR hM hpush .nil, .empty⟩
  -- shift extends the backbone of the top chain
  | shift hM hs =>
    cases hF with
    | cons hF₀ hR₀ hlt hpush hB =>  -- the top frame, with backbone hB
      -- the same frame, with x and the shifted letter at the end of the backbone
      exact ⟨d, _, [], _, by simpa using hv,
        .cons hF₀ hR₀ hlt hpush (hB.snoc hR hM hs), .empty⟩
  -- pop closes the top chain, which becomes a reduced sub-body of the chain below
  | pop hM hpop =>
    cases hF with
    | cons hF₀ hR₀ hlt hpush hB =>  -- the top frame, with backbone hB
      -- hin: backbone and x are the inner part of a support
      obtain ⟨xs, cs, hw, hin⟩ := hB.toInner hR hM
      -- one frame less; its chain, with its support, is the new reduced sub-body
      refine ⟨d + 1, _, _, _, ?_, hF₀.succ, .chain (.intro hR₀ hlt hpush hin hpop)⟩
      simpa [hw] using hv  -- the input read is the same

-- every configuration reached from ⟨⊥, q₀, v⟩ satisfies the invariant
theorem RunInv.of_stepsAbove {A : OPA α Q} {a q₀ v} {c : Config α Q}
    (h : StepsAbove A a ⟨[], q₀, v⟩ c) : RunInv A a q₀ v c := by
  induction h with
  | refl => exact ⟨0, [], [], q₀, by simp, .nil, .empty⟩  -- at the start: nothing read, empty stack
  | tail _ hs ih => exact ih.step hs  -- one more move: RunInv.step

/-! ## The correspondence -/

/-- **Runs and chain supports** (paper:834-838, corrected; DECISIONE 17).
Over a context with top symbol `a`, the automaton goes from an empty
relative stack in state `q`, with input `x ++ y`, back to an empty relative
stack in state `p` with input `y`, iff there is a chain support `q ↝ p`
for `x` in context `a` with lookahead `nextSymbol y`.

No condition relates `a` and `nextSymbol y`: a run over `x` never reads
`M(a, nextSymbol y)`. -/
-- ⟨⊥, q, xy⟩ ⊢* ⟨⊥, p, y⟩ over a   ⟺   x has a support q ↝ p in context a, lookahead next(y)
theorem stepsAbove_iff_chainSupport {A : OPA α Q} {a : Option α} {q p : Q}
    {x y : List α} (hx : x ≠ []) :
    StepsAbove A a ⟨[], q, x ++ y⟩ ⟨[], p, y⟩ ↔
      ∃ d, ChainSupport A d a q x p (nextSymbol y) := by
  constructor
  -- ⟹ : the invariant at the end, with empty stack: what was read is one sub-body, x
  · intro h
    -- the invariant at the end of the run
    obtain ⟨d, z, x', t, hv, hF, hR⟩ := RunInv.of_stepsAbove h
    cases hF  -- the stack is empty, so z = ε
    have hx' : x' = x := by simpa using hv  -- so what was read is exactly x
    subst hx'
    cases hR with
    | empty => exact absurd rfl hx  -- impossible: x is not empty
    | chain h => exact ⟨d, h⟩  -- this is the support
  -- ⟸ : a support gives a run
  · rintro ⟨d, h⟩
    exact h.stepsAbove y rfl  -- ChainSupport.stepsAbove

/-! ++ ## Acceptance

The instance of the correspondence at the empty stack, with no input left:
`a = #` and `y = []`. It is stated here, and not only in `Statements.lean`,
so that the modules that come before the statements can use it. -/

/-- ++ An accepting run on a nonempty word is a chain support for `#[w]#`
from an initial to a final state ("chain" up to the cell `M(#, #)`). -/
-- w ∈ L(A)   ⟺   #[w]# has a support q_i ↝ q_f, q_i ∈ I, q_f ∈ F   (w ≠ ε)
theorem accepts_iff_chainSupport (A : OPA α Q) {w : List α} (hw : w ≠ []) :
    Accepts A w ↔
      ∃ qi qf, qi ∈ A.I ∧ qf ∈ A.F ∧ ∃ d, ChainSupport A d none qi w qf none := by
  -- the correspondence above, with a = # and y = ε
  have key : ∀ qi qf, Steps A ⟨[], qi, w⟩ ⟨[], qf, []⟩ ↔
      ∃ d, ChainSupport A d none qi w qf none := by
    intro qi qf
    have h := stepsAbove_iff_chainSupport (A := A) (a := none) (q := qi) (p := qf)
      (y := []) hw
    -- x ε = x,  and over # the relative runs are the ordinary ones
    rw [List.append_nil, stepsAbove_none_iff] at h
    exact h
  constructor
  · rintro ⟨qi, qf, hi, hf, h⟩
    exact ⟨qi, qf, hi, hf, (key qi qf).mp h⟩  -- key, from left to right
  · rintro ⟨qi, qf, hi, hf, h⟩
    exact ⟨qi, qf, hi, hf, (key qi qf).mpr h⟩  -- key, from right to left

/-- ++ The empty word is accepted iff some initial state is final: from an
empty stack with no input, no move is possible. -/
-- ε ∈ L(A)   ⟺   I ∩ F ≠ ∅
theorem accepts_nil (A : OPA α Q) : Accepts A [] ↔ ∃ q, q ∈ A.I ∧ q ∈ A.F := by
  constructor
  · rintro ⟨qi, qf, hi, hf, h⟩
    -- no move at all, or a first move
    rcases h.cases_head with h | ⟨c, hc, -⟩
    · cases h; exact ⟨qi, hi, hf⟩  -- no move: qi = qf, both initial and final
    · cases hc  -- no first move is possible
  · rintro ⟨q, hi, hf⟩
    exact ⟨q, q, hi, hf, Relation.ReflTransGen.refl⟩  -- the run with no moves

end OPL
