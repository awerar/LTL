{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.State -- which valuations are states, the list allStates of
-- them, and the characteristic formulas chi and beta.
--
-- A valuation v is a row of bits over the ATOMS of P (its var, ○, □ and U
-- subformulas, without repetition), and holdsIn v reads any formula as
-- evalSkel at readingOf v (LTL.5-States.Valuation) -- the skeleton
-- evaluation of LTL.2-Syntax.Skel, the one LTL.Statement's (PC) uses.  So
-- every valuation respects the connectives, and one condition makes it a
-- state, the state condition: v makes each STATE INSTANCE true, the parts of
-- □ A ⇔ A ∧ ○ □ A and of (UExp) that speak of one instant only:
--
--   □ A ⇒ A          for □ A in sub P,
--   B ⇒ A U B        and   A U B ⇒ A ∨ B      for A U B in sub P.
--
-- Their other parts, about the next instant, are the transitions
-- (LTL.5-States.Step).  chi v has one literal per atom, the bits of v,
-- rather than one per subformula as in m4: the atoms fix the rest, and
-- LTL.5-States.Taut's tautProj projects any subformula's literal in one pc
-- node.  The arguments of □, ○ and U are read off the atoms, so each is
-- listed once.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.State (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P using (Val; holdsIn)

------------------------------------------------------------------------
-- The arguments of □ (boxes, the A with □ A in sub P), of ○ (nexts) and of
-- U (untils, the pairs (A , B) with A U B in sub P), each once, with their
-- round trips to sub P.

boxes : List Formula
boxes = concatMap □Arg (atoms P)

nexts : List Formula
nexts = concatMap ○Arg (atoms P)

untils : List (Formula × Formula)
untils = concatMap UArg (atoms P)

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

untilIn : {A B : Formula} -> A U B ∈ sub P -> (A , B) ∈ untils
untilIn m = ∈-concatMap⁺ UArg (∈-atoms⁺ P _ m refl) here

untilSub : {A B : Formula} -> (A , B) ∈ untils -> A U B ∈ sub P
untilSub {A} {B} m with ∈-concatMap⁻ UArg (atoms P) m
... | X , mX , k = atomSub P (subst (λ Y -> Y ∈ atoms P) (UArg-inv X k) mX)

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
-- The state instances.  The skeleton reads □ A, A U B and their arguments
-- as unrelated atoms, so these are the things a row can get wrong.  var
-- and ○ carry no local condition: ○ is handled by the transition relation.

boxInstance : Formula -> Formula
boxInstance A = □ A ⇒ A

untilInstances : Formula × Formula -> List Formula
untilInstances (A , B) = (B ⇒ A U B) ∷ (A U B ⇒ A ∨ B) ∷ []

stateInstances : List Formula
stateInstances = map boxInstance boxes ++ concatMap untilInstances untils

boxInstanceIn : ∀ⁱ[ A ∈ boxes ] □ A ⇒ A ∈ stateInstances
boxInstanceIn m =
  ∈-++⁺ˡ (map boxInstance boxes) (concatMap untilInstances untils)
         (∈-map⁺ boxInstance m)

untilNowIn : {A B : Formula} -> (A , B) ∈ untils -> B ⇒ A U B ∈ stateInstances
untilNowIn m =
  ∈-++⁺ʳ (map boxInstance boxes) (concatMap untilInstances untils)
         (∈-concatMap⁺ untilInstances m here)

untilLocalIn : {A B : Formula} -> (A , B) ∈ untils -> A U B ⇒ A ∨ B ∈ stateInstances
untilLocalIn m =
  ∈-++⁺ʳ (map boxInstance boxes) (concatMap untilInstances untils)
         (∈-concatMap⁺ untilInstances m (there here))

-- Conversely, which kind each state instance is.

data InstanceKind : Formula -> Set where
  ofBox        : (A : Formula) -> A ∈ boxes -> InstanceKind (□ A ⇒ A)
  ofUntilNow   : (A B : Formula) -> (A , B) ∈ untils -> InstanceKind (B ⇒ A U B)
  ofUntilLocal : (A B : Formula) -> (A , B) ∈ untils -> InstanceKind (A U B ⇒ A ∨ B)

instanceKind : ∀ⁱ[ X ∈ stateInstances ] InstanceKind X
instanceKind {X} m with ∈-++⁻ (map boxInstance boxes) (concatMap untilInstances untils) m
... | inl mb with ∈-map⁻ boxInstance boxes mb
...   | A , mA , refl = ofBox A mA
instanceKind {X} m | inr mu with ∈-concatMap⁻ untilInstances untils mu
...   | (A , B) , mAB , here         = ofUntilNow A B mAB
...   | (A , B) , mAB , there here   = ofUntilLocal A B mAB
...   | (A , B) , mAB , there (there ())

-- Every state instance is derivable: by □Elim, or a half of (UExp).

instanceDerivable : ∀[ X ∈ stateInstances ] ⊢ X
instanceDerivable X m with instanceKind m
... | ofBox A mA          = □Elim
... | ofUntilNow A B mu   = uNow
... | ofUntilLocal A B mu = uLocal

-- The state instances as one formula, derived once: one pc node
-- (taut⋀Intro) and a modus ponens per instance.  The tautologies of
-- LTL.5-States.Taut take it as their one premise, so each use of them
-- discharges the instances with a single modus ponens.

stateCondition : Formula
stateCondition = ⋀ stateInstances

stateConditionDerivable : ⊢ stateCondition
stateConditionDerivable =
  mpChain stateInstances instanceDerivable (pc (taut⋀Intro stateInstances))

------------------------------------------------------------------------
-- The state condition: v makes every state instance true.

-- A test built once from the instances, so that filter isState computes
-- them once.
meetsInstances : List Formula -> Val -> Bool
meetsInstances Xs v = all (holdsIn v) Xs

isState : Val -> Bool
isState = meetsInstances stateInstances

-- The states as a set, and the state condition read off a member.

States : Subset Val
States = ⟦ isState ⟧

inStates-at : {v : Val} -> v ∈ˢ States -> ∀[ X ∈ stateInstances ] holdsIn v X ≡ true
inStates-at {v} e = all-true (holdsIn v) stateInstances e

-- All the states: the valuations meeting the state condition.  St in m4.
allStates : List Val
allStates = filter isState (rows (atoms P))
