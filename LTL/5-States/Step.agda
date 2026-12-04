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
-- Read back (stepT1 to stepT5) these are the conditions (T1)-(T5); (T2),
-- (T3) are the halves of  □ A ⇔ A ∧ ○ □ A  and (T4), (T5) those of (UExp),
-- with ○ read as "at the successor", so sub P needs no closure.  Stated by
-- its demands, step is met exactly by what the step lemma
-- (LTL.5-States.StepLemma) derives under ○ (stepSkel, LTL.5-States.Taut).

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
-- m4's five conditions, each at a member of its own list: (T1) at the
-- arguments of ○, (T2) and (T3) at the arguments of □, (T4) and (T5) at
-- those of U.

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

-- Reading the conditions off a step.  A demand met fixes the bit at w of the
-- formula it is a literal of (litBit); where the demand on □ A, resp. A U B,
-- is made, that bit is the one at v (boxKept, untilKept).  Every lemma about
-- one step takes its two states, the formulas and their membership, and then
-- the step.

private
  litKept : (v w : Val) (A : Formula) {b : Bool} -> lit A b ∈ demands v -> step v w ≡ true
         -> holdsIn w A ≡ b
  litKept v w A {b} m st =
    litBit (readingOf w) A b (all-true (holdsIn w) (demands v) st (lit A b) m)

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

stepT1 : (v w : Val) (B : Formula) -> B ∈ nexts -> step v w ≡ true
      -> t1At v w B ≡ true
stepT1 v w B m st =
  subst (λ y -> holdsIn v (○ B) ⇔ᵇ y ≡ true)
        (sym (litKept v w B (∈-++⁺ˡ _ _ (∈-map⁺ (nextDemand v) m)) st))
        (⇔ᵇ-refl (holdsIn v (○ B)))

stepT2 : (v w : Val) (A : Formula) -> A ∈ boxes -> step v w ≡ true
      -> t2At v w A ≡ true
stepT2 v w A m st with holdsIn v (□ A) in e
... | true  =
  trans (boxKept v w A m (∨ᵇ-introˡ (holdsIn v (□ A)) (holdsIn v A) e) st) e
... | false = refl

stepT3 : (v w : Val) (A : Formula) -> A ∈ boxes -> step v w ≡ true
      -> t3At v w A ≡ true
stepT3 v w A m st with holdsIn v (□ A) in e | holdsIn v A in ea
... | true  | _     = refl
... | false | false = refl
... | false | true  =
  cong ¬ᵇ_ (trans (boxKept v w A m (∨ᵇ-introʳ (holdsIn v (□ A)) (holdsIn v A) ea) st)
                  e)

stepT4 : (v w : Val) (A B : Formula) -> (A , B) ∈ untils -> step v w ≡ true
      -> t4At v w (A , B) ≡ true
stepT4 v w A B m st with holdsIn v (A U B) in e | holdsIn v B in eb
... | false | _     = refl
... | true  | true  = refl
... | true  | false =
  trans (untilKept v w A B m
           (∨ᵇ-introˡ _ _ (∧ᵇ-intro (holdsIn v (A U B)) (¬ᵇ holdsIn v B)
                                    e (cong ¬ᵇ_ eb)))
           st)
        e

stepT5 : (v w : Val) (A B : Formula) -> (A , B) ∈ untils -> step v w ≡ true
      -> t5At v w (A , B) ≡ true
stepT5 v w A B m st with holdsIn v (A U B) in e | holdsIn v A in ea
... | true  | _     = refl
... | false | false = refl
... | false | true  =
  cong ¬ᵇ_ (trans (untilKept v w A B m
                     (∨ᵇ-introʳ (holdsIn v (A U B) ∧ᵇ ¬ᵇ holdsIn v B) _
                                (∧ᵇ-intro (¬ᵇ holdsIn v (A U B)) (holdsIn v A)
                                          (cong ¬ᵇ_ e) ea))
                     st)
                  e)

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
