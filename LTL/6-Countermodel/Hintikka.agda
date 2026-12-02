{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.6-Countermodel.Hintikka -- Hintikka's lemma: on a lasso, the state's bit
-- for a subformula agrees with its evaluation,
--
--   holdsIn (state at pos) A  =  evalAt loop A pos        for A in sub P,
--
-- where loop is the position the lasso loops back to.
--
-- By induction on A:
--
--   var       evalAt reads the state through holdsIn.
--   ⊤, ⊥, ¬, ⇒, ∧, ∨
--             holdsIn and evalAt are both the Boolean connective.
--   ○         (T1), at the transition posStep supplies.
--   □         If □ A is in the state, (T2) carries it along the run (carry)
--             and the state condition gives A at every stage of the orbit.
--             If not, globalFulfil gives a position of the orbit where A
--             fails, which refutes the conjunction.
--
-- globalFulfil, proved first, is where fairness enters: every eventuality
-- pending at a position of a fair lasso is fulfilled in its forward orbit.
-- All the lemmas are about one circuit, at the base point r of the lasso,
-- and hold at every valid position; hintikkaStart applies them at the start.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.6-Countermodel.Hintikka (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.State P
open import LTL.5-States.Step P
open import LTL.5-States.Closure P
open import LTL.5-States.StateGraph P using (Loop; Circuit; FairLoop)
open import LTL.5-States.Eventuality P
open import LTL.6-Countermodel.Lasso P

private variable
  v0 : Val

------------------------------------------------------------------------
-- Reading the state condition off a state of Ust

ustStateAt : (s : Val) -> s ∈ Ust -> (B : Formula)
          -> B ∈ boxes -> holdsIn s (□ B) ≡ true -> holdsIn s B ≡ true
ustStateAt s m B mb e =
  ⇒ᵇ-mp (holdsIn s (□ B)) (holdsIn s B)
        (inStates-at (ustInStates s m) B mb) e

------------------------------------------------------------------------
-- The lemmas below share the fair circuit of a lasso, at r.  Its loop lp
-- is opened in ValidAlong, and its head position loop is what the orbit
-- lemmas of LTL.4-Semantics.Orbit take.

module _ {r : Val} (c : Circuit evPreds Ust r) where

  private
    lp : Loop Ust r
    lp = Circuit.loop c

    loop : Pos
    loop = loopPos lp

  open ValidAlong lp

  ------------------------------------------------------------------------
  -- Fulfilment along the orbit
  --
  -- A valid position (s , rest) carries a walk from s to r.  trailPersist
  -- along it gives either a fulfilment among s ∷ rest, or the eventuality
  -- still pending at r, where circuitFair finds one on the cycle.  Both
  -- stretches lie in the orbit, so stem and cycle need no separate cases.

  globalFulfil : {pos : Pos} -> ValidPos r pos
              -> (A : Formula) -> A ∈ boxes
              -> Pending (posState pos) A
              -> ∃[ q ∈ orbit loop pos ] Fulfilled (posState q) A
  globalFulfil (vpos s rest wk subset) A mA pend =
    [ onOrbit (s , rest) (stretch⊆orbit loop (s , rest))
    , (λ pr -> onOrbit loop (cycle⊆orbit loop (s , rest)) (circuitFair c A mA pr)) ]
      (trailPersist A mA wk pend)
    where
      -- a state of a stretch inside the orbit, fulfilling it, is a witness
      onOrbit : (p : Pos) -> stretch p ⊆ orbit loop (s , rest)
             -> (∃[ z ∈ stretchStates p ] Fulfilled z A)
             -> ∃[ q ∈ orbit loop (s , rest) ] Fulfilled (posState q) A
      onOrbit p inOrbit (z , mz , ez) with ∈-stretchStates⁻ p mz
      ... | q , mq , refl = q , inOrbit q mq , ez

  ------------------------------------------------------------------------
  -- (T2) along the run, and its consequence at every position of an orbit

  □Along : (B : Formula) -> B ∈ boxes
        -> (pos : Pos) (t : Nat) -> ValidPos r pos
        -> holdsIn (posState pos) (□ B) ≡ true
        -> holdsIn (posState (posIter loop pos t)) (□ B) ≡ true
  □Along B mb pos zero    vp e = e
  □Along B mb pos (suc t) vp e =
    carry (posState (posIter loop pos t)) (posState (posIter loop pos (suc t)))
          B mb (snd (posStep (posIterValid pos t vp)))
          (□Along B mb pos t vp e)

  □True : (B : Formula) -> B ∈ boxes
       -> (pos q : Pos) -> ValidPos r pos -> q ∈ orbit loop pos
       -> holdsIn (posState pos) (□ B) ≡ true
       -> holdsIn (posState q) B ≡ true
  □True B mb pos q vp m e =
    orbit-all loop (λ p -> holdsIn (posState p) B ≡ true) pos
      (λ t -> ustStateAt (posState (posIter loop pos t))
                         (posIn (posIterValid pos t vp))
                         B mb (□Along B mb pos t vp e))
      q m

  ------------------------------------------------------------------------
  -- Hintikka's lemma

  hintikka : (A : Formula) -> A ∈ sub P
          -> (pos : Pos) -> ValidPos r pos
          -> holdsIn (posState pos) A ≡ evalAt loop A pos

  hintikka (var n) mA pos vp = refl

  hintikka ⊤ mA pos vp = refl

  hintikka ⊥ mA pos vp = refl

  hintikka (¬ B) mA pos vp =
    cong ¬ᵇ_ (hintikka B (sub-¬ P mA) pos vp)

  hintikka (B ⇒ C) mA pos vp =
    cong₂ _⇒ᵇ_ (hintikka B (sub-⇒L P mA) pos vp)
               (hintikka C (sub-⇒R P mA) pos vp)

  hintikka (B ∧ C) mA pos vp =
    cong₂ _∧ᵇ_ (hintikka B (sub-∧L P mA) pos vp)
               (hintikka C (sub-∧R P mA) pos vp)

  hintikka (B ∨ C) mA pos vp =
    cong₂ _∨ᵇ_ (hintikka B (sub-∨L P mA) pos vp)
               (hintikka C (sub-∨R P mA) pos vp)

  hintikka (○ B) mA pos vp =
    trans (⇔ᵇ-sound (holdsIn (posState pos) (○ B))
                    (holdsIn (posState (nextPos loop pos)) B)
                    (stepT1 (posState pos) (posState (nextPos loop pos))
                            B (nextIn mA) (snd (posStep vp))))
          (hintikka B (sub-○ P mA)
                    (nextPos loop pos) (fst (posStep vp)))

  hintikka (□ B) mA pos vp = by□
    where
      ih : (q : Pos) -> ValidPos r q
        -> holdsIn (posState q) B ≡ evalAt loop B q
      ih q vq = hintikka B (sub-□ P mA) q vq

      -- □ B holds: (T2) carries it, the state condition delivers B at
      -- every stage
      □Holds : holdsIn (posState pos) (□ B) ≡ true
            -> evalAt loop (□ B) pos ≡ true
      □Holds e =
        all-intro (evalAt loop B) (orbit loop pos) atQ
        where
          atQ : ∀[ q ∈ orbit loop pos ] evalAt loop B q ≡ true
          atQ q m =
            trans (sym (ih q (orbitValid pos q vp m)))
                  (□True B (boxIn mA) pos q vp m e)

      -- □ B fails: globalFulfil supplies the false conjunct
      □Fails : holdsIn (posState pos) (□ B) ≡ false
            -> evalAt loop (□ B) pos ≡ false
      □Fails e =
        fromGF (globalFulfil vp B (boxIn mA) e)
        where
          fromGF : (∃[ q ∈ orbit loop pos ] Fulfilled (posState q) B)
                -> evalAt loop (□ B) pos ≡ false
          fromGF (q , mq , eq) =
            eval□-false-intro loop B pos
              (q , mq , trans (sym (ih q (orbitValid pos q vp mq))) eq)

      by□ : holdsIn (posState pos) (□ B) ≡ evalAt loop (□ B) pos
      by□ with holdsIn (posState pos) (□ B) in e
      ... | true  = sym (□Holds e)
      ... | false = sym (□Fails e)

------------------------------------------------------------------------
-- Hintikka's lemma on a lasso, at its start

hintikkaStart : v0 ∈ Ust -> (l : Lasso v0)
             -> ∀[ A ∈ sub P ] holdsIn v0 A ≡ eval l A 0
hintikkaStart {v0} mv0 l A mA =
  hintikka (FairLoop.fairCircuit l) A mA (v0 , lassoRest l) (startValid mv0 l)
