{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.StepLemma -- the step lemma:
--
--   stepLemma : ⊢ (chi v) ⇒ ○ (beta (outs allStates v))
--
-- The successors of v are not enumerated.  The state condition and the
-- literals a step from v demands of its successor (demands,
-- LTL.5-States.Step) imply beta of the successors, a tautology (tautStep,
-- LTL.5-States.Taut).  The state condition is derivable
-- (stateConditionDerivable), and chi v implies each demand under ○.  So the
-- lemma is that one pc node, its first premise discharged by modus ponens,
-- put under ○, with the demands discharged by (K○) one at a time; its size
-- grows with sub P, not with the number of states.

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
chiProj v m = pc (tautProj v m)

-- The same, at the bit the state is known to have.

chiLit : (v : Val) {A : Formula} {b : Bool} -> A ∈ sub P -> holdsIn v A ≡ b
      -> ⊢ (chi v) ⇒ (lit A b)
chiLit v m e = subst (λ c -> ⊢ (chi v) ⇒ (lit _ c)) e (chiProj v m)

------------------------------------------------------------------------
-- What chi v says of the next instant.

module _ (v : Val) where

  private
    -- (T1): the literal of ○ B is ○ of the literal of B.
    nextMet : ∀[ B ∈ nexts ] ⊢ (chi v) ⇒ ○ (nextDemand v B)
    nextMet B m = lit○ (holdsIn v (○ B)) (chiProj v (nextSub m))

    -- (T2): □ A holds, so ○ □ A; (T3): □ A fails while A holds, so
    -- ○ ¬ □ A by ¬□Persist.  The bit of □ A at v says which.
    boxMet : ∀[ A ∈ demandedBoxes v ] ⊢ (chi v) ⇒ ○ (boxDemand v A)
    boxMet A m
      with boxSub (∈-filter⁻ (boxDemanded v) boxes m)
         | holdsIn v (□ A) in e | filter-prop (boxDemanded v) boxes A m
    ... | mA | true  | d = ⇒Trans (chiLit v mA e) □○□
    ... | mA | false | d =
      combine (chiLit v mA e) (chiLit v (sub-□ P mA) d) ¬□Persist

    -- (T4): A U B holds while B fails, so ○ (A U B) by uPersist; (T5):
    -- A U B fails while A holds, so ○ ¬ (A U B) by ¬uPersist.  The bit of
    -- A U B at v says which.
    untilMet : ∀[ AB ∈ demandedUntils v ] ⊢ (chi v) ⇒ ○ (untilDemand v AB)
    untilMet (A , B) m
      with untilSub (∈-filter⁻ (untilDemanded v) untils m)
         | holdsIn v (A U B) in e | filter-prop (untilDemanded v) untils (A , B) m
    ... | mU | true  | d =
      combine (chiLit v mU e)
              (chiLit v (sub-Uʳ P mU)
                     ([ ¬ᵇ-true (holdsIn v B) , (λ ()) ] (∨ᵇ-true _ _ d)))
              uPersist
    ... | mU | false | d =
      combine (chiLit v mU e) (chiLit v (sub-Uˡ P mU) d) ¬uPersist

    -- Discharging the premises X of a chain under ○, one (K○) each.
    peel : (Xs : List Formula) {Z : Formula}
        -> (∀[ X ∈ Xs ] ⊢ (chi v) ⇒ ○ X)
        -> ⊢ (chi v) ⇒ ○ (⇒List Xs Z) -> ⊢ (chi v) ⇒ ○ Z
    peel []       h d = d
    peel (X ∷ Xs) h d =
      peel Xs (λ z m -> h z (there m)) (combine d (h X here) k○)

  ----------------------------------------------------------------------
  -- The step lemma

  stepLemma : ⊢ (chi v) ⇒ ○ (beta (outs allStates v))
  stepLemma =
    peel (demands v)
         (forDemands v (λ X -> ⊢ (chi v) ⇒ ○ X) nextMet boxMet untilMet)
      (liftP (○Gen (mp (pc (tautStep v)) stateConditionDerivable)))
