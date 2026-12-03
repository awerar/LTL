{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.StepLemma -- the step lemma:
--
--   stepLemma : ⊢ (chi v) ⇒ ○ (beta (outs allStates v))
--
-- The successors of v are not enumerated.  chi v implies, under ○, each
-- literal a step from v demands of its successor (nextDemand, boxDemand,
-- untilDemand, LTL.5-States.Step) and each state instance; together these imply beta of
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

    -- (T4): A U B holds while B fails, so ○ (A U B) by uPersist; (T5):
    -- A U B fails while A holds, so ○ ¬ (A U B) by ¬uPersist.  The bit of
    -- A U B at v says which.
    untilBit : (A B : Formula) -> A U B ∈ sub P
            -> (b : Bool) -> holdsIn v (A U B) ≡ b
            -> b ∧ᵇ ¬ᵇ holdsIn v B ∨ᵇ ¬ᵇ b ∧ᵇ holdsIn v A ≡ true
            -> ⊢ (chi v) ⇒ ○ (lit (A U B) b)
    untilBit A B m true  e d =
      combine (chiAt m true e)
              (chiAt (sub-UR P m) false
                     ([ ¬ᵇ-true (holdsIn v B) , (λ ()) ] (∨ᵇ-true _ _ d)))
              uPersist
    untilBit A B m false e d =
      combine (chiAt m false e) (chiAt (sub-UL P m) true d) ¬uPersist

    untilMet : ∀[ AB ∈ demandedUntils v ] ⊢ (chi v) ⇒ ○ (untilDemand v AB)
    untilMet (A , B) m =
      untilBit A B (untilSub (∈-filter⁻ (untilDemanded v) untils m))
               (holdsIn v (A U B)) refl
               (filter-prop (untilDemanded v) untils (A , B) m)

    -- The state condition holds at every instant.
    instMet : ∀[ X ∈ stateInstances ] ⊢ (chi v) ⇒ ○ X
    instMet X m = liftP (○Gen (instanceDerivable X m))

    -- Discharging the premises X of a chain under ○, one (K○) each.
    peel : (Xs : List Formula) {Z : Formula}
        -> (∀[ X ∈ Xs ] ⊢ (chi v) ⇒ ○ X)
        -> ⊢ (chi v) ⇒ ○ (⇒List Xs Z) -> ⊢ (chi v) ⇒ ○ Z
    peel []       h d = d
    peel (X ∷ Xs) h d =
      peel Xs (λ z m -> h z (there m)) (combine d (h X here) k○)

    -- The same, for premises f y over a list ys.
    peelMap : {Y : Set} (f : Y -> Formula) (ys : List Y) {Z : Formula}
           -> (∀[ y ∈ ys ] ⊢ (chi v) ⇒ ○ (f y))
           -> ⊢ (chi v) ⇒ ○ (⇒List (map f ys) Z) -> ⊢ (chi v) ⇒ ○ Z
    peelMap f ys h = peel (map f ys) each
      where
        each : ∀[ X ∈ map f ys ] ⊢ (chi v) ⇒ ○ X
        each X m with ∈-map⁻ f ys m
        ... | y , my , refl = h y my

  ----------------------------------------------------------------------
  -- The step lemma

  stepLemma : ⊢ (chi v) ⇒ ○ (beta (outs allStates v))
  stepLemma =
    peelMap (untilDemand v) (demandedUntils v) untilMet
      (peelMap (boxDemand v) (demandedBoxes v) boxMet
        (peelMap (nextDemand v) nexts nextMet
          (peel stateInstances instMet
            (liftP (○Gen (pcTaut (tautStep v)))))))
