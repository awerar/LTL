{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Eventuality -- what an eventuality is, how it persists, and
-- the fairness set that asks for it to be fulfilled.
--
-- An eventuality is a promise about the future (LTL.5-States.Common): ¬ □ A
-- promises that A fails now or later, and A U B that B holds now or later.
-- A state sees only the present, so it records whether the promise is open
-- and whether it is kept right there.  Each □ A and each A U B in sub P
-- gives one, listed in eventualities:
--
--   pending e v    the promise is open at v:   □ A fails, resp. A U B holds;
--   fulfilled e v  the promise is kept at v:   A fails,   resp. B holds.
--
-- The state conditions pass an open promise on but never force it to be
-- kept: (T3), resp. (T4), leaves a pending eventuality pending at the
-- successor unless it is fulfilled now (persist, and along a walk
-- trailPersist).  A cycle of the state graph can therefore postpone it for
-- ever with every step legal.  This is what separates a path of the state
-- graph from a model, and it is the only thing fairness checks.  The
-- fairness set evPred e holds the states where the eventuality asks for
-- nothing: not pending, or fulfilled.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.Eventuality (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.State P
open import LTL.5-States.Step P
open import LTL.5-States.StateGraph P using (Trail; tNil; tCons)

------------------------------------------------------------------------
-- The eventualities of P, and what indexes each: an argument of □, or a
-- pair of arguments of U.

untilEv : Formula × Formula -> Eventuality
untilEv (A , B) = evU A B

eventualities : List Eventuality
eventualities = map ev□ boxes ++ map untilEv untils

Indexed : Eventuality -> Set
Indexed (ev□ A)   = A ∈ boxes
Indexed (evU A B) = (A , B) ∈ untils

∈-eventualities⁺ : (e : Eventuality) -> Indexed e -> e ∈ eventualities
∈-eventualities⁺ (ev□ A)   m =
  ∈-++⁺ˡ (map ev□ boxes) (map untilEv untils) (∈-map⁺ ev□ m)
∈-eventualities⁺ (evU A B) m =
  ∈-++⁺ʳ (map ev□ boxes) (map untilEv untils) (∈-map⁺ untilEv m)

∈-eventualities⁻ : ∀ⁱ[ e ∈ eventualities ] Indexed e
∈-eventualities⁻ m with ∈-++⁻ (map ev□ boxes) (map untilEv untils) m
... | inl mb with ∈-map⁻ ev□ boxes mb
...   | A , mA , refl = mA
∈-eventualities⁻ m | inr mu with ∈-map⁻ untilEv untils mu
...   | (A , B) , mAB , refl = mAB

------------------------------------------------------------------------
-- Pending and fulfilled, as tests.  A fact about them reads
-- pending e v ≡ true; "pending and not kept now" is that together with
-- fulfilled e v ≡ false.

pending : Eventuality -> Val -> Bool
pending (ev□ A)   z = ¬ᵇ holdsIn z (□ A)
pending (evU A B) z = holdsIn z (A U B)

fulfilled : Eventuality -> Val -> Bool
fulfilled (ev□ A)   z = ¬ᵇ holdsIn z A
fulfilled (evU A B) z = holdsIn z B

------------------------------------------------------------------------
-- Persistence: a pending eventuality stays pending unless it is fulfilled
-- now.  It is (T3), resp. (T4): where it is pending and unfulfilled, the
-- demand on □ A, resp. A U B, is made, and the step keeps the bit
-- (boxKept, untilKept).

persist : (v w : Val) (e : Eventuality)
       -> e ∈ eventualities
       -> step v w ≡ true
       -> pending e v ≡ true
       -> fulfilled e v ≡ false
       -> pending e w ≡ true
persist v w e me = byKind e (∈-eventualities⁻ me)
  where
    byKind : (e : Eventuality) -> Indexed e -> step v w ≡ true
          -> pending e v ≡ true -> fulfilled e v ≡ false -> pending e w ≡ true
    byKind (ev□ A) mA st pend a =
      trans (cong ¬ᵇ_ (boxKept v w A mA
                         (∨ᵇ-introʳ (holdsIn v (□ A)) (holdsIn v A)
                                    (¬ᵇ-false (holdsIn v A) a))
                         st))
            pend
    byKind (evU A B) mU st pend b =
      trans (untilKept v w A B mU
               (∨ᵇ-introˡ _ (¬ᵇ holdsIn v (A U B) ∧ᵇ holdsIn v A)
                  (∧ᵇ-intro (holdsIn v (A U B)) (¬ᵇ holdsIn v B) pend (cong ¬ᵇ_ b)))
               st)
            pend

-- Persistence along a walk, a Trail of the state graph from v to x: either
-- the eventuality is fulfilled at a state visited on the way, or it is still
-- pending at x.  Each step is persist.

trailPersist : (e : Eventuality) -> e ∈ eventualities
            -> {v : Val} {zs : List Val} {x : Val} -> Trail v zs x
            -> pending e v ≡ true
            -> (∃[ z ∈ v ∷ zs ] fulfilled e z ≡ true) ⊎ pending e x ≡ true
trailPersist e me tNil p = inr p
trailPersist e me (tCons {v} {w} {zs} {x} st wk) p with fulfilled e v in f
... | true  = inl (v , here , f)
... | false =
  [ (λ ez -> inl (there-∃ ez)) , inr ]
    (trailPersist e me wk (persist v w e me st p f))

------------------------------------------------------------------------
-- The fairness sets, one per eventuality (evPred is a set, though named
-- like a predicate).  A component where the eventuality is not pending
-- meets evPred e at any of its states, and one where it is pending meets
-- it only by fulfilling it,
-- so the graph search needs no proof that pending is the same throughout a
-- component.
--
-- It is built from the tests pending and fulfilled, so its two
-- readings below hold for every eventuality at once.

evPred : Eventuality -> Subset Val
evPred e = ⟦ (λ z -> ¬ᵇ pending e z ∨ᵇ fulfilled e z) ⟧

evPreds : List (Subset Val)
evPreds = map evPred eventualities

∈-evPreds⁺ : ∀ⁱ[ e ∈ eventualities ] evPred e ∈ evPreds
∈-evPreds⁺ m = ∈-map⁺ evPred m

∈-evPreds⁻ : ∀ⁱ[ g ∈ evPreds ] ∃[ e ∈ eventualities ] g ≡ evPred e
∈-evPreds⁻ m = ∈-map⁻ evPred eventualities m

-- The two readings of evPred e.  Inside it, where the eventuality is still
-- pending, it is fulfilled: what a fair lasso's witness gives.  Outside
-- it, the eventuality is pending and not fulfilled: the two hypotheses of
-- the refutation of a block.

evWitness : (e : Eventuality) (z : Val)
         -> z ∈ˢ evPred e -> pending e z ≡ true -> fulfilled e z ≡ true
evWitness e z ez pd =
  [ (λ np -> emptyElim (true≢false (trans (sym np) (cong ¬ᵇ_ pd))))
  , (λ f -> f)
  ] (∨ᵇ-true (¬ᵇ pending e z) (fulfilled e z) ez)

evMiss : (e : Eventuality) (z : Val)
      -> z ∉ˢ evPred e -> pending e z ≡ true × fulfilled e z ≡ false
evMiss e z ez =
  ¬ᵇ-false (pending e z) (∨ᵇ-falseˡ (¬ᵇ pending e z) (fulfilled e z) ez)
  , ∨ᵇ-falseʳ (¬ᵇ pending e z) (fulfilled e z) ez
