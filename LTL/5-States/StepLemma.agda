{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.StepLemma -- the step lemma:
--
--   stepLemma : ⊢ (chi v) ⇒ ○ (beta (outs allStates v))
--
-- The successors of v are not enumerated.  chi v implies, under ○, each
-- literal a step from v demands of its successor (nextDemand, boxDemand,
-- LTL.5-States.Step) and each state instance; together these imply beta of
-- the successors, a tautology (tautStep, LTL.5-States.Taut).  So the lemma
-- is that one pc node put under ○, with its premises discharged by (K○)
-- one at a time, and its size grows with sub P, not with the number of
-- states.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.StepLemma (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.State P
open import LTL.5-States.Step P
open import LTL.5-States.StateGraph P using (outs)
open import LTL.5-States.Taut P using (tautProj; tautStep)

------------------------------------------------------------------------
-- The literal of any subformula, out of chi.  chi has a literal per atom
-- only, so this is one pc node (tautProj) rather than a projection.

chiProj : (v : Val) -> ∀ⁱ[ A ∈ sub P ] ⊢ (chi v) ⇒ (litOf v A)
chiProj v m = pcTaut (tautProj v m)

------------------------------------------------------------------------
-- What chi v says of the next instant.

module _ (v : Val) where

  private
    chiAt : {A : Formula} -> A ∈ sub P -> (b : Bool) -> holdsIn v A ≡ b
         -> ⊢ (chi v) ⇒ (lit A b)
    chiAt m b e = subst (λ c -> ⊢ (chi v) ⇒ (lit _ c)) e (chiProj v m)

    -- (T1): the literal of ○ B is ○ of the literal of B.
    nextMet : ∀[ B ∈ nexts ] ⊢ (chi v) ⇒ ○ (nextDemand v B)
    nextMet B m = lit○ (holdsIn v (○ B)) (chiProj v (nextSub m))

    -- (T2): □ A holds, so ○ □ A; (T3): □ A fails while A holds, so
    -- ○ ¬ □ A by ¬□Persist.  The bit of □ A at v says which.
    boxBit : (A : Formula) -> □ A ∈ sub P
          -> (b : Bool) -> holdsIn v (□ A) ≡ b -> b ∨ᵇ holdsIn v A ≡ true
          -> ⊢ (chi v) ⇒ ○ (lit (□ A) b)
    boxBit A m true  e d = ⇒Trans (chiAt m true e) □○□
    boxBit A m false e d =
      combine (chiAt m false e) (chiAt (sub-□ P m) true d) ¬□Persist

    boxMet : ∀[ A ∈ demandedBoxes v ] ⊢ (chi v) ⇒ ○ (boxDemand v A)
    boxMet A m =
      boxBit A (boxSub (∈-filter⁻ (boxDemanded v) boxes m))
             (holdsIn v (□ A)) refl
             (filter-prop (boxDemanded v) boxes A m)

    -- The state condition holds at every instant.
    instMet : ∀[ B ∈ boxes ] ⊢ (chi v) ⇒ ○ (stateInstance B)
    instMet B m = liftP (○Gen □Elim)

    -- Discharging the premises X of a chain under ○, one (K○) each.
    peel : {Y : Set} (f : Y -> Formula) (ys : List Y) {Z : Formula}
        -> (∀[ y ∈ ys ] ⊢ (chi v) ⇒ ○ (f y))
        -> ⊢ (chi v) ⇒ ○ (⇒List (map f ys) Z) -> ⊢ (chi v) ⇒ ○ Z
    peel f []       h d = d
    peel f (y ∷ ys) h d =
      peel f ys (λ z m -> h z (there m)) (combine d (h y here) k○)

  ----------------------------------------------------------------------
  -- The step lemma

  stepLemma : ⊢ (chi v) ⇒ ○ (beta (outs allStates v))
  stepLemma =
    peel (boxDemand v) (demandedBoxes v) boxMet
      (peel (nextDemand v) nexts nextMet
        (peel stateInstance boxes instMet
          (liftP (○Gen (pcTaut (tautStep v))))))
