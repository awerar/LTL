{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.State -- which valuations are states, the list allStates of
-- them, and the characteristic formulas chi and beta.
--
-- A valuation v is a row of bits over the ATOMS of P (its var, ○ and □
-- subformulas, without repetition), and holdsIn v reads any formula as
-- evalSkel at readingOf v (LTL.5-States.Valuation) -- the skeleton
-- evaluation of LTL.2-Syntax.Skel, the one LTL.Statement's (PC) uses.  So
-- every valuation respects the connectives, and one condition makes it a state, the
-- state condition: □ A in v implies A in v.  chi v has one
-- literal per atom, the bits of v, rather than one per subformula as in m4:
-- the atoms fix the rest, and LTL.5-States.Taut's tautProj projects any
-- subformula's literal in one pc node.  The arguments of □ and of ○ are
-- read off the atoms, so each is listed once.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.State (P : Formula) where

open import LTL.2-Syntax.Deriv
open import LTL.1-Lib.Subsets using (Subset; ⟦_⟧; _∈ˢ_)
open import LTL.5-States.Valuation P using (Val; holdsIn)

------------------------------------------------------------------------
-- The arguments of □ (boxes, the A with □ A in sub P) and of ○ (nexts),
-- each once, with their round trips to sub P.  The eventuality of □ A is
-- ¬ □ A: pending at a state where □ A fails, fulfilled at one where A fails.
-- boxes indexes the eventualities by A.

boxes : List Formula
boxes = concatMap □Arg (atoms P)

nexts : List Formula
nexts = concatMap ○Arg (atoms P)

boxIn : {A : Formula} -> □ A ∈ sub P -> A ∈ boxes
boxIn m = ∈-concatMap⁺ □Arg (∈-atoms⁺ P _ m refl) here

boxSub : ∀ⁱ[ A ∈ boxes ] □ A ∈ sub P
boxSub {A} m with ∈-concatMap⁻ □Arg (atoms P) m
... | X , mX , k = atomSub P (subst (λ Y -> Y ∈ atoms P) (□Arg-inv X k) mX)

nextIn : {A : Formula} -> ○ A ∈ sub P -> A ∈ nexts
nextIn m = ∈-concatMap⁺ ○Arg (∈-atoms⁺ P _ m refl) here

nextSub : ∀ⁱ[ A ∈ nexts ] ○ A ∈ sub P
nextSub {A} m with ∈-concatMap⁻ ○Arg (atoms P) m
... | X , mX , k = atomSub P (subst (λ Y -> Y ∈ atoms P) (○Arg-inv X k) mX)

------------------------------------------------------------------------
-- The characteristic formula chi v of a valuation, and beta vs, the
-- disjunction of chi over a list of valuations.

-- The literal of A that v makes true.
litOf : Val -> Formula -> Formula
litOf v A = lit A (holdsIn v A)

-- The atoms of P, each signed by its bit in v (lits, LTL.2-Syntax.Skel).
chi : Val -> Formula
chi v = ⋀ (lits v)

beta : List Val -> Formula
beta vs = ⋁ (map chi vs)

------------------------------------------------------------------------
-- The state condition, imposed at each argument A of □: v makes its
-- instance □ A ⇒ A true.  The skeleton reads □ A and A as unrelated atoms,
-- so this is the one thing a row can get wrong.  var and ○ carry no local
-- condition: ○ is handled by the transition relation (LTL.5-States.Step).

stateInstance : Formula -> Formula
stateInstance A = □ A ⇒ A

stateAt : Val -> Formula -> Bool
stateAt v A = holdsIn v (stateInstance A)

isState : Val -> Bool
isState v = all (stateAt v) boxes

-- The states as a set, and the state condition read off a member.

States : Subset Val
States = ⟦ isState ⟧

inStates-at : {v : Val} -> v ∈ˢ States -> ∀[ B ∈ boxes ] stateAt v B ≡ true
inStates-at {v} e = all-true (stateAt v) boxes e

-- All the states: the valuations meeting the state condition.  St in m4.
allStates : List Val
allStates = filter isState (rows (atoms P))
