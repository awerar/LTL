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

-- A list with one formula per demand, kind by kind.
kindwise : Val -> (Formula -> Formula) -> (Formula -> Formula)
        -> (Formula × Formula -> Formula) -> List Formula
kindwise v f g h = map f nexts ++ map g (demandedBoxes v) ++ map h (demandedUntils v)

demands : Val -> List Formula
demands v = kindwise v (nextDemand v) (boxDemand v) (untilDemand v)

-- The same list, from the atoms As in place of atoms P: demands v is
-- demandsOver (atoms P) v by unfolding.
demandsOver : List Formula -> Val -> List Formula
demandsOver As v =
  map (nextDemand v) (concatMap ○Arg As)
  ++ map (boxDemand v) (filter (boxDemanded v) (concatMap □Arg As))
  ++ map (untilDemand v) (filter (untilDemanded v) (concatMap UArg As))

meetsAll : List Formula -> Val -> Bool
meetsAll ds w = all (holdsIn w) ds

-- step v computes demands v from the atoms stored in v's row, which costs
-- no formula comparisons, and is a test of w built once: filter (step v) ws
-- computes the demands once.
step : Val -> Val -> Bool
step v = meetsAll (demandsOver (rowAtoms v) v)

demandsOver-≡ : (v : Val) -> demandsOver (rowAtoms v) v ≡ demands v
demandsOver-≡ v = cong (λ As -> demandsOver As v) (rowAtoms-≡ v)

stepMeets : (v w : Val) -> step v w ≡ true -> all (holdsIn w) (demands v) ≡ true
stepMeets v w = subst (λ ds -> all (holdsIn w) ds ≡ true) (demandsOver-≡ v)

meetsStep : (v w : Val) -> all (holdsIn w) (demands v) ≡ true -> step v w ≡ true
meetsStep v w = subst (λ ds -> all (holdsIn w) ds ≡ true) (sym (demandsOver-≡ v))

-- A property of every member, shown kind by kind.

private
  onMap : {Y : Set} (Q : Formula -> Set) (f : Y -> Formula) (ys : List Y)
       -> ∀[ y ∈ ys ] Q (f y) -> ∀[ X ∈ map f ys ] Q X
  onMap Q f ys h X m with ∈-map⁻ f ys m
  ... | y , my , refl = h y my

forKinds : (v : Val) (f g : Formula -> Formula) (h : Formula × Formula -> Formula)
           (Q : Formula -> Set)
        -> ∀[ B ∈ nexts ] Q (f B)
        -> ∀[ A ∈ demandedBoxes v ] Q (g A)
        -> ∀[ AB ∈ demandedUntils v ] Q (h AB)
        -> ∀[ X ∈ kindwise v f g h ] Q X
forKinds v f g h Q hn hb hu X m with ∈-++⁻ (map f nexts) _ m
... | inl mn = onMap Q f nexts hn X mn
... | inr mr with ∈-++⁻ (map g (demandedBoxes v)) _ mr
...   | inl mb = onMap Q g (demandedBoxes v) hb X mb
...   | inr mu = onMap Q h (demandedUntils v) hu X mu

forDemands : (v : Val) (Q : Formula -> Set)
          -> ∀[ B ∈ nexts ] Q (nextDemand v B)
          -> ∀[ A ∈ demandedBoxes v ] Q (boxDemand v A)
          -> ∀[ AB ∈ demandedUntils v ] Q (untilDemand v AB)
          -> ∀[ X ∈ demands v ] Q X
forDemands v = forKinds v (nextDemand v) (boxDemand v) (untilDemand v)

------------------------------------------------------------------------
-- Transitions: the theorem behind each demand.  A demand is a Boolean
-- requirement on the successor; its transition proves it holds next, as
-- ℓ₁ ⇒ … ⇒ ℓₖ ⇒ ○ X, with X the demand and the premises ℓᵢ literals at v.
-- Where v makes the atom true, resp. false, the transition is
--
--   ○ B     ○ B ⇒ ○ B                         ¬ ○ B ⇒ ○ ¬ B                 (T1)
--   □ A     □ A ⇒ ○ □ A                 (T2)  ¬ □ A ⇒ A ⇒ ○ ¬ □ A          (T3)
--   A U B   A U B ⇒ ¬ B ⇒ ○ (A U B)     (T4)  ¬ (A U B) ⇒ A ⇒ ○ ¬ (A U B)  (T5)
--
-- each derived in LTL.5-States.StepLemma.  chi v makes every premise true,
-- so chi v, the transitions and (K○) give the step lemma as one pc node
-- (tautTransitions, LTL.5-States.Taut).

-- The transition for demand X: the literals at v of pre imply X next.
transitionOf : Val -> List Formula -> Formula -> Formula
transitionOf v pre X = ⇒List (map (litOf v) pre) (○ X)

nextTransition : Val -> Formula -> Formula
nextTransition v B = transitionOf v (○ B ∷ []) (nextDemand v B)

-- Only the premises the rule needs: □ A alone, or ¬ □ A with A.
boxPremises : Val -> Formula -> List Formula
boxPremises v A = if holdsIn v (□ A) then (□ A ∷ []) else (□ A ∷ A ∷ [])

boxTransition : Val -> Formula -> Formula
boxTransition v A = transitionOf v (boxPremises v A) (boxDemand v A)

-- A U B with ¬ B, or ¬ (A U B) with A.
untilPremises : Val -> Formula × Formula -> List Formula
untilPremises v (A , B) =
  if holdsIn v (A U B) then (A U B ∷ B ∷ []) else (A U B ∷ A ∷ [])

untilTransition : Val -> Formula × Formula -> Formula
untilTransition v (A , B) = transitionOf v (untilPremises v (A , B)) (untilDemand v (A , B))

transitions : Val -> List Formula
transitions v = kindwise v (nextTransition v) (boxTransition v) (untilTransition v)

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
    litBit (readingOf w) A b (all-true (holdsIn w) (demands v) (stepMeets v w st) (lit A b) m)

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
