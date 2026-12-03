{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Step -- the transition relation step v w:
--
--   (T1)  for ○ B in sub P:    ○ B in v  iff  B in w
--   (T2)  for □ A in sub P:    □ A in v  implies  □ A in w
--   (T3)  for □ A in sub P:    □ A not in v and A in v  implies  □ A not in w
--   (T4)  for A U B in sub P:  A U B in v and B not in v  implies  A U B in w
--   (T5)  for A U B in sub P:  A U B not in v and A in v  implies  A U B not in w
--
-- (T2) and (T3) are the two halves of  □ A ⇔ A ∧ ○ □ A  with ○ □ A read as
-- "□ A at the successor", and (T4) and (T5) are the halves of (UExp)
-- read the same way; the state instances are the remaining parts
-- (LTL.5-States.State).  Keeping them here lets sub P stand in for a
-- closure, and makes persistence hold by definition.  Each condition runs
-- over its own list (nexts, boxes, untils); what they demand of a successor
-- is read off as literals (nextDemand, boxDemand, untilDemand).

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.Step (P : Formula) where

open import LTL.2-Syntax.Deriv
open import LTL.5-States.Valuation P using (Val; holdsIn)
open import LTL.5-States.State P

------------------------------------------------------------------------
-- The five conditions, each imposed at its own list: (T1) at the arguments
-- of ○, (T2) and (T3) at the arguments of □, (T4) and (T5) at those of U.

t1At : Val -> Val -> Formula -> Bool
t1At v w B = holdsIn v (○ B) ⇔ᵇ holdsIn w B

t2At : Val -> Val -> Formula -> Bool
t2At v w A = holdsIn v (□ A) ⇒ᵇ holdsIn w (□ A)

t3At : Val -> Val -> Formula -> Bool
t3At v w A = ¬ᵇ holdsIn v (□ A) ∧ᵇ holdsIn v A ⇒ᵇ ¬ᵇ holdsIn w (□ A)

t4At : Val -> Val -> Formula × Formula -> Bool
t4At v w (A , B) = holdsIn v (A U B) ∧ᵇ ¬ᵇ holdsIn v B ⇒ᵇ holdsIn w (A U B)

t5At : Val -> Val -> Formula × Formula -> Bool
t5At v w (A , B) = ¬ᵇ holdsIn v (A U B) ∧ᵇ holdsIn v A ⇒ᵇ ¬ᵇ holdsIn w (A U B)

t1All t2All t3All t4All t5All : Val -> Val -> Bool
t1All v w = all (t1At v w) nexts
t2All v w = all (t2At v w) boxes
t3All v w = all (t3At v w) boxes
t4All v w = all (t4At v w) untils
t5All v w = all (t5At v w) untils

step : Val -> Val -> Bool
step v w = t1All v w ∧ᵇ t2All v w ∧ᵇ t3All v w ∧ᵇ t4All v w ∧ᵇ t5All v w

-- Reading each condition off a step, at a member of the list step itself
-- runs over.  Every lemma about one step takes, in this order, its two
-- states, the formulas and their membership, and the step.

stepAll : (v w : Val) -> step v w ≡ true
       -> t1All v w ≡ true × t2All v w ≡ true × t3All v w ≡ true
        × t4All v w ≡ true × t5All v w ≡ true
stepAll v w st with ∧ᵇ-split (t1All v w) _ st
... | e1 , r1 with ∧ᵇ-split (t2All v w) _ r1
... | e2 , r2 with ∧ᵇ-split (t3All v w) _ r2
... | e3 , r3 with ∧ᵇ-split (t4All v w) _ r3
... | e4 , e5 = e1 , e2 , e3 , e4 , e5

stepT1 : (v w : Val) (B : Formula) -> B ∈ nexts -> step v w ≡ true
      -> t1At v w B ≡ true
stepT1 v w B m st = all-true (t1At v w) nexts (fst (stepAll v w st)) B m

stepT2 : (v w : Val) (A : Formula) -> A ∈ boxes -> step v w ≡ true
      -> t2At v w A ≡ true
stepT2 v w A m st =
  all-true (t2At v w) boxes (fst (snd (stepAll v w st))) A m

stepT3 : (v w : Val) (A : Formula) -> A ∈ boxes -> step v w ≡ true
      -> t3At v w A ≡ true
stepT3 v w A m st =
  all-true (t3At v w) boxes (fst (snd (snd (stepAll v w st)))) A m

stepT4 : (v w : Val) (A B : Formula) -> (A , B) ∈ untils -> step v w ≡ true
      -> t4At v w (A , B) ≡ true
stepT4 v w A B m st =
  all-true (t4At v w) untils (fst (snd (snd (snd (stepAll v w st))))) (A , B) m

stepT5 : (v w : Val) (A B : Formula) -> (A , B) ∈ untils -> step v w ≡ true
      -> t5At v w (A , B) ≡ true
stepT5 v w A B m st =
  all-true (t5At v w) untils (snd (snd (snd (snd (stepAll v w st))))) (A , B) m

------------------------------------------------------------------------
-- What a step from v demands of its successor, as literals: the step lemma
-- (LTL.5-States.StepLemma) derives each under ○, and any state meeting
-- them all is a successor (stepDemands, LTL.5-States.Taut).
--
--   (T1)       for B in nexts, B with the bit of ○ B at v;
--   (T2), (T3) for A in boxes, □ A with its bit at v, unless both □ A and A
--              fail at v (demandedBoxes), where neither condition applies;
--   (T4), (T5) for (A , B) in untils, A U B with its bit at v, where the
--              premise of one of them holds at v (demandedUntils).

nextDemand : Val -> Formula -> Formula
nextDemand v B = lit B (holdsIn v (○ B))

boxDemanded : Val -> Formula -> Bool
boxDemanded v A = holdsIn v (□ A) ∨ᵇ holdsIn v A

demandedBoxes : Val -> List Formula
demandedBoxes v = filter (boxDemanded v) boxes

boxDemand : Val -> Formula -> Formula
boxDemand v A = lit (□ A) (holdsIn v (□ A))

untilDemanded : Val -> Formula × Formula -> Bool
untilDemanded v (A , B) =
  holdsIn v (A U B) ∧ᵇ ¬ᵇ holdsIn v B ∨ᵇ ¬ᵇ holdsIn v (A U B) ∧ᵇ holdsIn v A

demandedUntils : Val -> List (Formula × Formula)
demandedUntils v = filter (untilDemanded v) untils

untilDemand : Val -> Formula × Formula -> Formula
untilDemand v (A , B) = lit (A U B) (holdsIn v (A U B))

------------------------------------------------------------------------
-- (T2), read off.  Hintikka's lemma uses it to carry  □ A  along a run.
-- (T3) and (T4), read off the same way, are persistence of an eventuality
-- (LTL.5-States.Eventuality).

carry : (v w : Val) (A : Formula)
     -> A ∈ boxes
     -> step v w ≡ true
     -> holdsIn v (□ A) ≡ true
     -> holdsIn w (□ A) ≡ true
carry v w A mA st box =
  ⇒ᵇ-mp (holdsIn v (□ A)) (holdsIn w (□ A)) (stepT2 v w A mA st) box
