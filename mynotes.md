# my notes on lean 4 

## arguments
() explicit, you write it when you use the theorem
{} implicit, lean works it out from the other arguments
[] instance, lean searches for it among the known facts (?) e.g. \alpha is finite

## kind of proofs.
for example in opl_union, a proof is a term, the whole proof is three theorems composed

the other kind of proofs are tactics and thegoal state, the proof is written as a sequence of tactics 
for example, sub_unionM_right states: if two matrices are compatible, the second is contained in their union.
Before the first tactic the goal state is the statement it self.
Goal state
α : Type
Γ₁ Γ₂ : OPAlphabet α
hc : Γ₁.Compatible Γ₂
⊢ Γ₂.Sub (unionM Γ₁ Γ₂)
Γ₂.Sub (unionM Γ₁ Γ₂) is by definition ∀a b r, Γ2.M a b = some r → (unionM Γ1 Γ2).M a b =
some r. To prove a “for all … if … then”, take arbitrary objects and assume the premise. That is
intro:
Goal state after intro a b r h
a b : Option α
r : Prec
h : Γ₂.M a b = some r
⊢ (unionM Γ₁ Γ₂).M a b = some r
(From here on the lines that do not change are omitted.) The union is defined by cases on Γ1.M a b,
so the proof splits on that value. rcases h₁ : Γ₁.M a b with _ | r₁ makes two goals, one
for none and one for some r₁, and in each it records which case we are in as a hypothesis h₁:
The two goals after rcases
case none
h : Γ₂.M a b = some r
h₁ : Γ₁.M a b = none
⊢ (unionM Γ₁ Γ₂).M a b = some r
case some
h : Γ₂.M a b = some r
r₁ : Prec
h₁ : Γ₁.M a b = some r₁
⊢ (unionM Γ₁ Γ₂).M a b = some r

in the end each goal is closed by a simp(flication), which rewrites the goal with the facts in the breackets unitil it becomes true.

| Tactic | What it does |
| --- | --- |
| `intro x h` | goal `∀x, A → B`: take `x`, assume `h : A`, goal becomes `B` |
| `exact t` | close the goal with the term `t` |
| `refine t` | like `exact`, but `t` may contain holes `?_`, which become new goals |
| `constructor` | goal `A ∧ B` or `A ↔ B`: split it in two |
| `⟨a, b, c⟩` | anonymous constructor: builds a proof of `∃x, P ∧ Q` from a witness and two proofs. It is a term, used with `exact` or `refine` |
| `obtain ⟨x, h₁, h₂⟩ := h` | the converse: from `h : ∃ x, P ∧ Q` get `x`, `h₁ : P`, `h₂ : Q`. A dash `-` discards a component |
| `rcases h with p | q` | the same, with alternatives: `|` separates the cases of a disjunction or of an inductive type |
| `rintro ⟨x, h⟩` | `intro` followed by `obtain` on what was introduced |
| `cases h with | c₁ … => …` | case analysis on a hypothesis of an inductive type: one goal for each constructor that could have produced `h`. Impossible constructors disappear by themselves |
| `induction h with …` | the same, plus an induction hypothesis in the recursive cases |
| `rw [e]` | rewrite the goal with the equation or equivalence `e`, left to right. `rw [e] at h` rewrites a hypothesis |
| `simp [lemmas]` | simplify with Mathlib’s rewriting rules plus the given ones, as far as possible. `simp at h` simplifies a hypothesis; `simp only [..]` uses the given rules only |
| `simpa using t` | simplify both the goal and `t`, then close the goal with `t` |
| `have h : A := t` | prove an intermediate fact and name it |
| `subst h` | with `h : x = t`, replace `x` by `t` everywhere |
| `by_cases h : P` | two goals: one with `h : P`, one with `h : ¬P` |
| `rfl` | close a goal `a = a`, also when the two sides are equal only after unfolding definitions |
| `decide` | close a goal by computing it (for finite, concrete statements) |
| `trivial` | close the goal `True` |
| `absurd h₁ h₂` | from `h₁ : P` and `h₂ : ¬P`, anything |
| `h ▸ t` | transport the term `t` along the equation `h`: a rewrite written as a term |
| `fun x => t` | a function: the term that proves `∀x, . . .` or `A → B` |
| `inferInstance` | “find the instance yourself”: for instance that a product of two finite types is finite |

## existentials
a lot of statements have "there exists an automaton such that"  
a proof therefore begins by unpacking the hypotheses and ends by packing the conclusion.

## some notations
| Lean | Meaning |
| --- | --- |
| `Option α`; `none`, `some a` | $\Sigma \cup \{\#\}$; `none` is $\#$, `some a` is the letter $a$ |
| `G.M a b = some .lt` (`.eq`, `.gt`) | $a \lessdot b$ ($a \doteq b$, $a \gtrdot b$) |
| `G.M a b = none`; `(G.M a b).isSome` | the cell is empty; the cell is not empty |
| `List α`; `[]`, `a :: x`, `x ++ y` | words; the empty word, $a$ followed by $x$, concatenation |
| `Set Q`; `q ∈ A.I` | a set of states; membership |
| `∃! q, P q` | there is exactly one $q$ such that $P$ |
| `Relation.ReflTransGen r` | the reflexive and transitive closure of $r$: zero or more steps |
| `Language α`; $L_1 + L_2$, $L_1 \sqcap L_2$ | a set of words; union, intersection |
| `Finite Q`; `Fintype.card Q` | $Q$ is finite; its number of elements |
| `Unit`, `()` | the type with one element, and that element |
| `Fin k`; $\alpha \oplus \beta$, `.inl`, `.inr` | the numbers $0, \dots, k - 1$; a disjoint union and its two injections |
| `Finset (Fin k)` | a finite set of indices |
| `B <:+ T` | the list $B$ is a suffix of the list $T$ |