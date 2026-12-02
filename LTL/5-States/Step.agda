{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Step -- the transition relation step v w:
--
--   (T1)  for ○ B in sub P:  ○ B in v  iff  B in w
--   (T2)  for □ A in sub P:  □ A in v  implies  □ A in w
--   (T3)  for □ A in sub P:  □ A not in v and A in v  implies  □ A not in w
--
-- (T2) and (T3) are the two halves of  □ A ⇔ A ∧ ○ □ A  with ○ □ A read as
-- "□ A at the successor"; the state condition is the remaining half
-- (LTL.5-States.State).  Keeping them here lets
-- sub P stand in for a closure, and makes persistence hold by definition.
-- Each condition runs over its own list (nexts, boxes); what they demand
-- of a successor is read off as literals (nextDemand, boxDemand).

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.Step (P : Formula) where

open import LTL.2-Syntax.Deriv
open import LTL.5-States.Valuation P using (Val; holdsIn)
open import LTL.5-States.State P

------------------------------------------------------------------------
-- The three conditions, each imposed at its own list: (T1) at the arguments
-- of ○, (T2) and (T3) at the arguments of □.

t1At : Val -> Val -> Formula -> Bool
t1At v w B = holdsIn v (○ B) ⇔ᵇ holdsIn w B

t2At : Val -> Val -> Formula -> Bool
t2At v w A = holdsIn v (□ A) ⇒ᵇ holdsIn w (□ A)

t3At : Val -> Val -> Formula -> Bool
t3At v w A = ¬ᵇ holdsIn v (□ A) ∧ᵇ holdsIn v A ⇒ᵇ ¬ᵇ holdsIn w (□ A)

t1All t2All t3All : Val -> Val -> Bool
t1All v w = all (t1At v w) nexts
t2All v w = all (t2At v w) boxes
t3All v w = all (t3At v w) boxes

step : Val -> Val -> Bool
step v w = t1All v w ∧ᵇ t2All v w ∧ᵇ t3All v w

-- Reading each condition off a step, at an argument of ○ (T1) or of □
-- (T2, T3), the lists step itself runs over.  Every lemma about one step
-- takes, in this order, its two states, the formula and its membership, and
-- the step.

stepT23 : (v w : Val) -> step v w ≡ true -> t2All v w ∧ᵇ t3All v w ≡ true
stepT23 v w st = snd (∧ᵇ-split (t1All v w) (t2All v w ∧ᵇ t3All v w) st)

stepT1 : (v w : Val) (B : Formula) -> B ∈ nexts -> step v w ≡ true
      -> t1At v w B ≡ true
stepT1 v w B m st =
  all-true (t1At v w) nexts
           (fst (∧ᵇ-split (t1All v w) (t2All v w ∧ᵇ t3All v w) st)) B m

stepT2 : (v w : Val) (A : Formula) -> A ∈ boxes -> step v w ≡ true
      -> t2At v w A ≡ true
stepT2 v w A m st =
  all-true (t2At v w) boxes
           (fst (∧ᵇ-split (t2All v w) (t3All v w) (stepT23 v w st))) A m

stepT3 : (v w : Val) (A : Formula) -> A ∈ boxes -> step v w ≡ true
      -> t3At v w A ≡ true
stepT3 v w A m st =
  all-true (t3At v w) boxes
           (snd (∧ᵇ-split (t2All v w) (t3All v w) (stepT23 v w st))) A m

------------------------------------------------------------------------
-- What a step from v demands of its successor, as literals: the step lemma
-- (LTL.5-States.StepLemma) derives each under ○, and any state meeting
-- them all is a successor (stepDemands, LTL.5-States.Taut).
--
--   (T1)       for B in nexts, B with the bit of ○ B at v;
--   (T2), (T3) for A in boxes, □ A with its bit at v, unless both □ A and A
--              fail at v (demandedBoxes), where neither condition applies.

nextDemand : Val -> Formula -> Formula
nextDemand v B = lit B (holdsIn v (○ B))

boxDemanded : Val -> Formula -> Bool
boxDemanded v A = holdsIn v (□ A) ∨ᵇ holdsIn v A

demandedBoxes : Val -> List Formula
demandedBoxes v = filter (boxDemanded v) boxes

boxDemand : Val -> Formula -> Formula
boxDemand v A = lit (□ A) (holdsIn v (□ A))

------------------------------------------------------------------------
-- (T2), read off.  Hintikka's lemma uses it to carry  □ A  along a run.  (T3), read off the
-- same way, is persistence of an eventuality (LTL.5-States.Eventuality).

carry : (v w : Val) (A : Formula)
     -> A ∈ boxes
     -> step v w ≡ true
     -> holdsIn v (□ A) ≡ true
     -> holdsIn w (□ A) ≡ true
carry v w A mA st box =
  ⇒ᵇ-mp (holdsIn v (□ A)) (holdsIn w (□ A)) (stepT2 v w A mA st) box
