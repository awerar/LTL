{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Eventuality -- what an eventuality is, how it persists, and
-- the fairness set that asks for it to be fulfilled.
--
-- ¬ □ A says that A fails now or later: it is ◇ ¬ A, a promise about the
-- future.  A state sees only the present, so it records whether the promise
-- is open and whether it is kept right there.  Each □ A in sub P gives one
-- eventuality, indexed by A ∈ boxes:
--
--   Pending v A    □ A fails at v: the promise is open at v;
--   Fulfilled v A  A fails at v: the promise is kept at v.
--
-- The state conditions pass an open promise on but never force it to be
-- kept: (T3) leaves a pending eventuality pending at the successor unless
-- it is fulfilled now (persist, and along a walk trailPersist).  A cycle of
-- the state graph can therefore postpone it for ever with every step legal.
-- This is what separates a path of the state graph from a model, and it is
-- the only thing fairness checks.  The fairness set evPred A holds the
-- states where the eventuality asks for nothing: not pending, or fulfilled.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.Eventuality (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.State P
open import LTL.5-States.Step P
open import LTL.5-States.StateGraph P using (Trail; tNil; tCons)

------------------------------------------------------------------------
-- Pending and fulfilled, at the eventuality ¬ □ A of an A in boxes.

Pending : Val -> Formula -> Set
Pending v A = holdsIn v (□ A) ≡ false

Fulfilled : Val -> Formula -> Set
Fulfilled v A = holdsIn v A ≡ false

------------------------------------------------------------------------
-- Persistence: a pending eventuality stays pending unless it is fulfilled
-- now.  It is (T3), read off.

persist : (v w : Val) (A : Formula)
       -> A ∈ boxes
       -> step v w ≡ true
       -> Pending v A
       -> holdsIn v A ≡ true
       -> Pending w A
persist v w A mA st pend a =
  ¬ᵇ-true (holdsIn w (□ A))
          (⇒ᵇ-mp (¬ᵇ holdsIn v (□ A) ∧ᵇ holdsIn v A) (¬ᵇ holdsIn w (□ A))
                 (stepT3 v w A mA st)
                 (∧ᵇ-intro (¬ᵇ holdsIn v (□ A)) (holdsIn v A) (cong ¬ᵇ_ pend) a))

-- Persistence along a walk, a Trail of the state graph from v to x: either
-- the eventuality is fulfilled at a state visited on the way, or it is still
-- pending at x.  Each step is persist.

trailPersist : (A : Formula) -> A ∈ boxes
            -> {v : Val} {zs : List Val} {x : Val} -> Trail v zs x
            -> Pending v A
            -> (∃[ z ∈ v ∷ zs ] Fulfilled z A) ⊎ Pending x A
trailPersist A mb tNil e = inr e
trailPersist A mb (tCons {v} {w} {zs} {x} st wk) e with holdsIn v A in ea
... | false = inl (v , here , ea)
... | true  =
  [ (λ f -> inl (there-∃ f)) , inr ]
    (trailPersist A mb wk (persist v w A mb st e ea))

------------------------------------------------------------------------
-- The fairness sets, one per eventuality (named evPred after m5).  A
-- component where the eventuality is not pending meets evPred A at any of
-- its states, and one where it is pending meets it only by fulfilling it,
-- so the graph search needs no proof that pending is the same throughout a
-- component.

evPred : Formula -> Subset Val
evPred A = ⟦ (λ z -> holdsIn z (□ A) ∨ᵇ ¬ᵇ holdsIn z A) ⟧

evPreds : List (Subset Val)
evPreds = map evPred boxes

∈-evPreds⁺ : ∀ⁱ[ A ∈ boxes ] evPred A ∈ evPreds
∈-evPreds⁺ m = ∈-map⁺ evPred m

∈-evPreds⁻ : ∀ⁱ[ g ∈ evPreds ] ∃[ A ∈ boxes ] g ≡ evPred A
∈-evPreds⁻ m = ∈-map⁻ evPred boxes m

-- The two readings of evPred A.  Inside it, where the eventuality is still
-- pending, it is fulfilled: what a fair lasso's witness gives.  Outside
-- it, the eventuality is pending and not fulfilled: the two hypotheses of
-- the refutation of a block.

evWitness : (A : Formula) (z : Val)
         -> z ∈ˢ evPred A -> Pending z A -> Fulfilled z A
evWitness A z ez pd =
  [ (λ e1 -> emptyElim (true≢false (trans (sym e1) pd)))
  , ¬ᵇ-true (holdsIn z A)
  ] (∨ᵇ-true (holdsIn z (□ A)) (¬ᵇ holdsIn z A) ez)

evMiss : (A : Formula) (z : Val)
      -> z ∉ˢ evPred A -> Pending z A × holdsIn z A ≡ true
evMiss A z ez =
  ∨ᵇ-falseˡ (holdsIn z (□ A)) (¬ᵇ holdsIn z A) ez
  , ¬ᵇ-false (holdsIn z A) (∨ᵇ-falseʳ (holdsIn z (□ A)) (¬ᵇ holdsIn z A) ez)
