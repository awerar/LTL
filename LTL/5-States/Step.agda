{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Step -- the transition relation step v w: w makes true every
-- literal that a step from v demands of it (demands v):
--
--   for ○ B in sub P:    B with the bit of ○ B at v                 (T1)
--   for □ A in sub P:    □ A with its bit at v, where □ A or A
--                        holds at v                            (T2), (T3)
--   for A U B in sub P:  A U B with its bit at v, where A U B and
--                        not B, or not A U B and A, hold at v  (T4), (T5)
--
-- Read back (nextKept, boxKept, untilKept) these are the conditions
-- (T1)-(T5); (T2), (T3) are the halves of  □ A ⇔ A ∧ ○ □ A  and (T4), (T5)
-- those of (UExp), with ○ read as "at the successor", so sub P needs no
-- closure.  Stated by its demands, step is met exactly by what the step
-- lemma (LTL.5-States.StepLemma) derives under ○ (stepSkel,
-- LTL.5-States.Taut).

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.Step (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P using (Val; holdsIn)
open import LTL.5-States.State P

------------------------------------------------------------------------
-- What a step from v demands of its successor, one literal for each member
-- of nexts, demandedBoxes v and demandedUntils v.  A □ A or A U B is left
-- free where neither of its two conditions applies at v.

nextDemand : Val -> Formula -> Formula
nextDemand v B = lit B (holdsIn v (○ B))

boxDemanded : Val -> Formula -> Bool
boxDemanded v A = holdsIn v (□ A) ∨ᵇ holdsIn v A

demandedBoxes : Val -> List Formula
demandedBoxes v = filter (boxDemanded v) boxes

boxDemand : Val -> Formula -> Formula
boxDemand v A = litOf v (□ A)

untilDemanded : Val -> Formula × Formula -> Bool
untilDemanded v (A , B) =
  holdsIn v (A U B) ∧ᵇ ¬ᵇ holdsIn v B ∨ᵇ ¬ᵇ holdsIn v (A U B) ∧ᵇ holdsIn v A

demandedUntils : Val -> List (Formula × Formula)
demandedUntils v = filter (untilDemanded v) untils

untilDemand : Val -> Formula × Formula -> Formula
untilDemand v (A , B) = litOf v (A U B)

demands : Val -> List Formula
demands v = map (nextDemand v) nexts
         ++ map (boxDemand v) (demandedBoxes v)
         ++ map (untilDemand v) (demandedUntils v)

step : Val -> Val -> Bool
step v w = all (holdsIn w) (demands v)

-- A property of every demand, shown kind by kind.

private
  onMap : {Y : Set} (Q : Formula -> Set) (f : Y -> Formula) (ys : List Y)
       -> ∀[ y ∈ ys ] Q (f y) -> ∀[ X ∈ map f ys ] Q X
  onMap Q f ys h X m with ∈-map⁻ f ys m
  ... | y , my , refl = h y my

forDemands : (v : Val) (Q : Formula -> Set)
          -> ∀[ B ∈ nexts ] Q (nextDemand v B)
          -> ∀[ A ∈ demandedBoxes v ] Q (boxDemand v A)
          -> ∀[ AB ∈ demandedUntils v ] Q (untilDemand v AB)
          -> ∀[ X ∈ demands v ] Q X
forDemands v Q hn hb hu X m with ∈-++⁻ (map (nextDemand v) nexts) _ m
... | inl mn = onMap Q (nextDemand v) nexts hn X mn
... | inr mr with ∈-++⁻ (map (boxDemand v) (demandedBoxes v)) _ mr
...   | inl mb = onMap Q (boxDemand v) (demandedBoxes v) hb X mb
...   | inr mu = onMap Q (untilDemand v) (demandedUntils v) hu X mu

------------------------------------------------------------------------
-- Reading a step back.  A demand met fixes the bit at w of the formula it
-- is a literal of (litBit).  So the bit of B at w is that of ○ B at v
-- ((T1), nextKept), and where the demand on □ A, resp. A U B, is made, the
-- bit at w is the one at v (boxKept: (T2) and (T3); untilKept: (T4) and
-- (T5)).  Every lemma about one step takes its two states, the formulas and
-- their membership, and then the step.

private
  litKept : (v w : Val) (A : Formula) {b : Bool} -> lit A b ∈ demands v -> step v w ≡ true
         -> holdsIn w A ≡ b
  litKept v w A {b} m st =
    litBit (readingOf w) A b (all-true (holdsIn w) (demands v) st (lit A b) m)

nextKept : (v w : Val) (B : Formula) -> B ∈ nexts -> step v w ≡ true
        -> holdsIn w B ≡ holdsIn v (○ B)
nextKept v w B m = litKept v w B (∈-++⁺ˡ _ _ (∈-map⁺ (nextDemand v) m))

boxKept : (v w : Val) (A : Formula) -> A ∈ boxes -> boxDemanded v A ≡ true
       -> step v w ≡ true -> holdsIn w (□ A) ≡ holdsIn v (□ A)
boxKept v w A m d =
  litKept v w (□ A)
    (∈-++⁺ʳ (map (nextDemand v) nexts) _
       (∈-++⁺ˡ (map (boxDemand v) (demandedBoxes v)) _
          (∈-map⁺ (boxDemand v) (∈-filter⁺ (boxDemanded v) boxes m d))))

untilKept : (v w : Val) (A B : Formula) -> (A , B) ∈ untils
         -> untilDemanded v (A , B) ≡ true
         -> step v w ≡ true -> holdsIn w (A U B) ≡ holdsIn v (A U B)
untilKept v w A B m d =
  litKept v w (A U B)
    (∈-++⁺ʳ (map (nextDemand v) nexts) _
       (∈-++⁺ʳ (map (boxDemand v) (demandedBoxes v)) _
          (∈-map⁺ (untilDemand v) (∈-filter⁺ (untilDemanded v) untils m d))))

------------------------------------------------------------------------
-- (T2): □ A holding at v holds at w.  Hintikka's lemma uses it to carry
-- □ A along a run; (T3) and (T4) are persistence of an eventuality
-- (LTL.5-States.Eventuality).

carry : (v w : Val) (A : Formula)
     -> A ∈ boxes
     -> step v w ≡ true
     -> holdsIn v (□ A) ≡ true
     -> holdsIn w (□ A) ≡ true
carry v w A mA st box =
  trans (boxKept v w A mA (∨ᵇ-introˡ (holdsIn v (□ A)) (holdsIn v A) box) st) box
