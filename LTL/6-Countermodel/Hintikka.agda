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
--   U         Unfolding (evalU-unfold) one step at a time.  If A U B is in
--             the state, globalFulfil gives an iterate t where B holds;
--             until then B fails, so the state instance A U B ⇒ A ∨ B
--             gives A and (T4) passes A U B on, by induction on t.  If
--             not, B fails (by the instance B ⇒ A U B), and wherever A
--             holds (T5) passes the failure on, by induction along the
--             finite scan.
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
        (inStates-at (ustInStates s m) (□ B ⇒ B) (boxInstanceIn mb)) e

-- The two instances of A U B: B gives A U B, and A U B without B gives A.

ustUntilNow : (s : Val) -> s ∈ Ust -> (A B : Formula) -> (A , B) ∈ untils
           -> holdsIn s B ≡ true -> holdsIn s (A U B) ≡ true
ustUntilNow s m A B mu e =
  ⇒ᵇ-mp (holdsIn s B) (holdsIn s (A U B))
        (inStates-at (ustInStates s m) (B ⇒ A U B) (untilNowIn mu)) e

ustUntilLocal : (s : Val) -> s ∈ Ust -> (A B : Formula) -> (A , B) ∈ untils
             -> holdsIn s (A U B) ≡ true -> holdsIn s B ≡ false
             -> holdsIn s A ≡ true
ustUntilLocal s m A B mu e eb =
  [ (λ ea -> ea) , (λ e2 -> emptyElim (true≢false (trans (sym e2) eb))) ]
    (∨ᵇ-true (holdsIn s A) (holdsIn s B)
       (⇒ᵇ-mp (holdsIn s (A U B)) (holdsIn s A ∨ᵇ holdsIn s B)
              (inStates-at (ustInStates s m) (A U B ⇒ A ∨ B) (untilLocalIn mu)) e))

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
              -> ∀[ e ∈ eventualities ] (pending e (posState pos) ≡ true
                   -> ∃[ q ∈ orbit loop pos ] fulfilled e (posState q) ≡ true)
  globalFulfil (vpos s rest wk subset) e me pend =
    [ onOrbit (s , rest) (stretch⊆orbit loop (s , rest))
    , (λ pr -> onOrbit loop (cycle⊆orbit loop (s , rest)) (circuitFair c e me pr)) ]
      (trailPersist e me wk pend)
    where
      -- a state of a stretch inside the orbit, fulfilling it, is a witness
      onOrbit : (p : Pos) -> stretch p ⊆ orbit loop (s , rest)
             -> (∃[ z ∈ stretchStates p ] fulfilled e z ≡ true)
             -> ∃[ q ∈ orbit loop (s , rest) ] fulfilled e (posState q) ≡ true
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
        fromGF (globalFulfil vp (ev□ B) (∈-eventualities⁺ (ev□ B) (boxIn mA)) (cong ¬ᵇ_ e))
        where
          fromGF : (∃[ q ∈ orbit loop pos ] fulfilled (ev□ B) (posState q) ≡ true)
                -> evalAt loop (□ B) pos ≡ false
          fromGF (q , mq , eq) =
            eval□-false-intro loop B pos
              (q , mq , trans (sym (ih q (orbitValid pos q vp mq)))
                              (¬ᵇ-true (holdsIn (posState q) B) eq))

      by□ : holdsIn (posState pos) (□ B) ≡ evalAt loop (□ B) pos
      by□ with holdsIn (posState pos) (□ B) in e
      ... | true  = sym (□Holds e)
      ... | false = sym (□Fails e)

  hintikka (B U C) mU pos vp = byU
    where
      mBC : (B , C) ∈ untils
      mBC = untilIn mU

      ihB : (q : Pos) -> ValidPos r q -> holdsIn (posState q) B ≡ evalAt loop B q
      ihB q vq = hintikka B (sub-UL P mU) q vq

      ihC : (q : Pos) -> ValidPos r q -> holdsIn (posState q) C ≡ evalAt loop C q
      ihC q vq = hintikka C (sub-UR P mU) q vq

      -- C now: unfolding makes B U C true
      byC : (q : Pos) -> ValidPos r q -> holdsIn (posState q) C ≡ true
         -> evalAt loop (B U C) q ≡ true
      byC q vq ec =
        trans (evalU-unfold loop B C q)
              (∨ᵇ-introˡ (evalAt loop C q) _ (trans (sym (ihC q vq)) ec))

      -- B U C holds, and C holds t steps on: induction on t.  Before C,
      -- the instance B U C ⇒ B ∨ C gives B and (T4) passes B U C on.
      uTrue : (t : Nat) (q : Pos) -> ValidPos r q
           -> holdsIn (posState q) (B U C) ≡ true
           -> holdsIn (posState (posIter loop q t)) C ≡ true
           -> evalAt loop (B U C) q ≡ true
      uTrue zero    q vq e ec = byC q vq ec
      uTrue (suc t) q vq e ec with holdsIn (posState q) C in eC
      ... | true  = byC q vq eC
      ... | false =
        trans (evalU-unfold loop B C q)
              (∨ᵇ-introʳ (evalAt loop C q) _
                 (∧ᵇ-intro (evalAt loop B q) _
                    (trans (sym (ihB q vq))
                           (ustUntilLocal (posState q) (posIn vq) B C mBC e eC))
                    (uTrue t (nextPos loop q) (fst (posStep vq)) eNext
                           (subst (λ p -> holdsIn (posState p) C ≡ true)
                                  (sym (posIter-next loop q t)) ec))))
        where
          eNext : holdsIn (posState (nextPos loop q)) (B U C) ≡ true
          eNext =
            ⇒ᵇ-mp (holdsIn (posState q) (B U C) ∧ᵇ ¬ᵇ holdsIn (posState q) C)
                  (holdsIn (posState (nextPos loop q)) (B U C))
                  (stepT4 (posState q) (posState (nextPos loop q)) B C mBC
                          (snd (posStep vq)))
                  (∧ᵇ-intro (holdsIn (posState q) (B U C)) (¬ᵇ holdsIn (posState q) C)
                            e (cong ¬ᵇ_ eC))

      -- B U C fails: the scan of n positions is false, by induction on n.
      -- C fails (by the instance C ⇒ B U C), and where B holds (T5) passes
      -- the failure of B U C on.
      uFalse : (n : Nat) (q : Pos) -> ValidPos r q
            -> holdsIn (posState q) (B U C) ≡ false
            -> untilList (evalAt loop B) (evalAt loop C) (orbitN loop n q) ≡ false
      uFalse zero    q vq e = refl
      uFalse (suc n) q vq e =
        subst (λ x -> x ∨ᵇ evalAt loop B q ∧ᵇ rest ≡ false)
              (sym (trans (sym (ihC q vq)) noC)) noBnext
        where
          rest : Bool
          rest = untilList (evalAt loop B) (evalAt loop C) (orbitN loop n (nextPos loop q))

          noC : holdsIn (posState q) C ≡ false
          noC = refuteTrue (holdsIn (posState q) C) λ ec ->
            true≢false (trans (sym (ustUntilNow (posState q) (posIn vq) B C mBC ec)) e)

          noBnext : evalAt loop B q ∧ᵇ rest ≡ false
          noBnext with holdsIn (posState q) B in eB
          ... | false =
            subst (λ x -> x ∧ᵇ rest ≡ false) (sym (trans (sym (ihB q vq)) eB)) refl
          ... | true  =
            ∧ᵇ-false-introʳ (evalAt loop B q) rest
              (uFalse n (nextPos loop q) (fst (posStep vq))
                 (¬ᵇ-true (holdsIn (posState (nextPos loop q)) (B U C))
                    (⇒ᵇ-mp (¬ᵇ holdsIn (posState q) (B U C) ∧ᵇ holdsIn (posState q) B)
                           (¬ᵇ holdsIn (posState (nextPos loop q)) (B U C))
                           (stepT5 (posState q) (posState (nextPos loop q)) B C mBC
                                   (snd (posStep vq)))
                           (∧ᵇ-intro (¬ᵇ holdsIn (posState q) (B U C))
                                     (holdsIn (posState q) B) (cong ¬ᵇ_ e) eB))))

      -- B U C holds: globalFulfil gives a position of the orbit where C
      -- holds, an iterate of pos.
      uHolds : holdsIn (posState pos) (B U C) ≡ true
            -> evalAt loop (B U C) pos ≡ true
      uHolds e with globalFulfil vp (evU B C) (∈-eventualities⁺ (evU B C) mBC) e
      ... | q , mq , eq with ∈orbit-iter loop pos q mq
      ...   | t , et =
        uTrue t pos vp e (subst (λ p -> holdsIn (posState p) C ≡ true) (sym et) eq)

      byU : holdsIn (posState pos) (B U C) ≡ evalAt loop (B U C) pos
      byU with holdsIn (posState pos) (B U C) in e
      ... | true  = sym (uHolds e)
      ... | false =
        sym (uFalse (length (stretch pos) + length (stretch loop)) pos vp e)

------------------------------------------------------------------------
-- Hintikka's lemma on a lasso, at its start

hintikkaStart : v0 ∈ Ust -> (l : Lasso v0)
             -> ∀[ A ∈ sub P ] holdsIn v0 A ≡ eval l A 0
hintikkaStart {v0} mv0 l A mA =
  hintikka (FairLoop.fairCircuit l) A mA (v0 , lassoRest l) (startValid mv0 l)
