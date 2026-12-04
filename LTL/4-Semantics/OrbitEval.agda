{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.4-Semantics.OrbitEval -- the Boolean evaluation of formulas on a lasso,
-- and its soundness: every derivable formula is true at every position.
--
-- The states have any type S, and read s n is the truth value of variable n
-- in s.  LTL.6-Countermodel.Lasso takes S to be valuations;
-- LTL.8-Procedures.Correct takes it to be LTL.Statement's Instant.
--
-- evalAt has one clause per constructor: ○ is one step of nextPos, □ A is
-- the conjunction of A over the forward orbit (LTL.4-Semantics.Orbit), and
-- A U B scans the orbit in order (untilList), so the recursion is
-- structural.  The orbit holds every position the run reaches, so a first B
-- is on it; the scan unfolds like Until itself (evalU-unfold), since past
-- the stem the orbit is the cycle twice, and scanning a list twice is
-- scanning it once.  It is total on all formulas and positions, so
-- soundness holds for any derivable C at any position.
--
-- In soundness, (PC) holds because evalAt reads the connectives as evalSkel
-- does, and (K ○) and (Lin) because evalAt commutes with ○ definitionally.
-- (K □) is pointwise on one orbit; (Exp) needs the orbit to contain the
-- position, its successor and the successor's orbit (iter∈orbit).  (Ind) is
-- the one with content: A propagates along posIter pos t by induction on t,
-- and every member of the orbit is such a posIter (orbit-all).  (UExp) is
-- evalU-unfold, and (UEv) holds because a true scan meets B on the orbit,
-- which refutes □ ¬ B.

open import LTL.2-Syntax.Deriv
open import LTL.1-Lib.ListTests using (untilList; untilList-twice; untilList-true⁻)

module LTL.4-Semantics.OrbitEval (S : Set) (read : S -> Nat -> Bool) where

open import LTL.4-Semantics.Orbit S

module _ (loop : Pos) where

  ------------------------------------------------------------------------
  -- The Boolean evaluation at a position

  evalAt : Formula -> Pos -> Bool
  evalAt (var n) pos = read (posState pos) n
  evalAt ⊤       pos = true
  evalAt ⊥       pos = false
  evalAt (¬ A)   pos = ¬ᵇ evalAt A pos
  evalAt (A ⇒ B) pos = evalAt A pos ⇒ᵇ evalAt B pos
  evalAt (A ∧ B) pos = evalAt A pos ∧ᵇ evalAt B pos
  evalAt (A ∨ B) pos = evalAt A pos ∨ᵇ evalAt B pos
  evalAt (○ A)   pos = evalAt A (nextPos loop pos)
  evalAt (□ A)   pos = all (evalAt A) (orbit loop pos)
  evalAt (A U B) pos = untilList (evalAt A) (evalAt B) (orbit loop pos)

  ------------------------------------------------------------------------
  -- The two ways of using it

  eval□-true : (A : Formula) (pos : Pos)
            -> evalAt (□ A) pos ≡ true
            -> ∀[ q ∈ orbit loop pos ] evalAt A q ≡ true
  eval□-true A pos = all-true (evalAt A) (orbit loop pos)

  eval□-intro : (A : Formula) (pos : Pos)
             -> (∀[ q ∈ orbit loop pos ] evalAt A q ≡ true)
             -> evalAt (□ A) pos ≡ true
  eval□-intro A pos = all-intro (evalAt A) (orbit loop pos)

  eval□-false-intro : (A : Formula) (pos : Pos)
                   -> (∃[ q ∈ orbit loop pos ] evalAt A q ≡ false)
                   -> evalAt (□ A) pos ≡ false
  eval□-false-intro A pos = all-false-intro (evalAt A) (orbit loop pos)

  ------------------------------------------------------------------------
  -- Until unfolds: B now, or A now and A U B at the successor.  Walking on
  -- (s , w ∷ ws), the orbit is pos followed by the successor's orbit.  At
  -- the end of a stretch the successor is loop, whose orbit is its stretch
  -- twice (orbit-split), while pos's orbit continues with that stretch once
  -- (orbitN-stretch).

  evalU-unfold : (A B : Formula) (pos : Pos)
              -> evalAt (A U B) pos
               ≡ evalAt B pos ∨ᵇ evalAt A pos ∧ᵇ evalAt (A U B) (nextPos loop pos)
  evalU-unfold A B (s , w ∷ ws) = refl
  evalU-unfold A B (s , [])     =
    cong (λ u -> evalAt B (s , []) ∨ᵇ evalAt A (s , []) ∧ᵇ u)
         (trans (cong (untilList (evalAt A) (evalAt B)) (orbitN-stretch loop loop))
                (sym (trans (cong (untilList (evalAt A) (evalAt B)) (orbit-split loop loop))
                            (untilList-twice (evalAt A) (evalAt B) (stretch loop)))))

  -- A true A U B has a witness: B at some iterate t, and A at every earlier
  -- one.  The scan of n positions from p is read off position by position.

  evalU-witness : (A B : Formula) (pos : Pos) -> evalAt (A U B) pos ≡ true
               -> Σ[ t ∈ Nat ] (evalAt B (posIter loop pos t) ≡ true
                                × ((j : Nat) -> j <ⁿ t ≡ true
                                     -> evalAt A (posIter loop pos j) ≡ true))
  evalU-witness A B pos = scan (orbitLength loop pos) pos
    where
      scan : (n : Nat) (p : Pos)
          -> untilList (evalAt A) (evalAt B) (orbitN loop n p) ≡ true
          -> Σ[ t ∈ Nat ] (evalAt B (posIter loop p t) ≡ true
                           × ((j : Nat) -> j <ⁿ t ≡ true
                                -> evalAt A (posIter loop p j) ≡ true))
      scan zero    p ()
      scan (suc n) p e with evalAt B p in eb
      ... | true  = zero , eb , (λ j ())
      ... | false with ∧ᵇ-split (evalAt A p) _ e
      ...   | ea , rest with scan n (nextPos loop p) rest
      ...     | t , bt , at =
        suc t , subst (λ q -> evalAt B q ≡ true) (posIter-next loop p t) bt , before
        where
          before : (j : Nat) -> j <ⁿ suc t ≡ true -> evalAt A (posIter loop p j) ≡ true
          before zero    lt = ea
          before (suc j) lt = subst (λ q -> evalAt A q ≡ true) (posIter-next loop p j) (at j lt)

  -- Conversely, a witness makes A U B true: unfold once per step before it.

  evalU-intro : (A B : Formula) (pos : Pos) (t : Nat)
             -> evalAt B (posIter loop pos t) ≡ true
             -> ((j : Nat) -> j <ⁿ t ≡ true -> evalAt A (posIter loop pos j) ≡ true)
             -> evalAt (A U B) pos ≡ true
  evalU-intro A B pos zero    bt at =
    trans (evalU-unfold A B pos) (∨ᵇ-introˡ (evalAt B pos) _ bt)
  evalU-intro A B pos (suc t) bt at =
    trans (evalU-unfold A B pos)
      (∨ᵇ-introʳ (evalAt B pos) _
         (∧ᵇ-intro (evalAt A pos) _ (at zero refl)
            (evalU-intro A B (nextPos loop pos) t
               (subst (λ q -> evalAt B q ≡ true) (sym (posIter-next loop pos t)) bt)
               (λ j lt -> subst (λ q -> evalAt A q ≡ true) (sym (posIter-next loop pos j))
                                (at (suc j) lt)))))

  ------------------------------------------------------------------------
  -- Conjunction, as (Exp) and (Lin) need it

  eval∧-intro : (A B : Formula) (pos : Pos)
             -> evalAt A pos ≡ true -> evalAt B pos ≡ true
             -> evalAt (A ∧ B) pos ≡ true
  eval∧-intro A B pos = ∧ᵇ-intro (evalAt A pos) (evalAt B pos)

  ------------------------------------------------------------------------
  -- (K □)

  k□Sound : (A B : Formula) (pos : Pos)
         -> evalAt (□ (A ⇒ B) ⇒ □ A ⇒ □ B) pos ≡ true
  k□Sound A B pos =
    ⇒ᵇ-intro (evalAt (□ (A ⇒ B)) pos)
             (evalAt (□ A) pos ⇒ᵇ evalAt (□ B) pos)
             (λ e1 -> ⇒ᵇ-intro (evalAt (□ A) pos)
                               (evalAt (□ B) pos) (body e1))
    where
      body : evalAt (□ (A ⇒ B)) pos ≡ true
          -> evalAt (□ A) pos ≡ true
          -> evalAt (□ B) pos ≡ true
      body e1 e2 =
        eval□-intro B pos
          (λ q m ->
             ⇒ᵇ-mp (evalAt A q) (evalAt B q)
                   (eval□-true (A ⇒ B) pos e1 q m)
                   (eval□-true A pos e2 q m))

  ------------------------------------------------------------------------
  -- (Exp)

  expSound : (A : Formula) (pos : Pos)
          -> evalAt (□ A ⇒ A ∧ ○ A ∧ ○ □ A) pos ≡ true
  expSound A pos =
    ⇒ᵇ-intro (evalAt (□ A) pos)
              (evalAt (A ∧ ○ A ∧ ○ □ A) pos) body
    where
      body : evalAt (□ A) pos ≡ true
          -> evalAt (A ∧ ○ A ∧ ○ □ A) pos ≡ true
      body eb =
        eval∧-intro A (○ A ∧ ○ □ A) pos
          (eval□-true A pos eb pos (iter∈orbit loop pos zero))
          (eval∧-intro (○ A) (○ □ A) pos
            (eval□-true A pos eb (nextPos loop pos)
                        (iter∈orbit loop pos (suc zero)))
            (eval□-intro A (nextPos loop pos)
                         (λ q m ->
                            eval□-true A pos eb q
                                       (nextOrbit⊆orbit loop pos q m))))

  ------------------------------------------------------------------------
  -- (Ind): A propagates along the run, since the hypothesis is available at
  -- every stage and the orbit consists exactly of those stages.

  indSound : (A : Formula) (pos : Pos)
          -> evalAt (□ (A ⇒ ○ A) ⇒ A ⇒ □ A) pos ≡ true
  indSound A pos =
    ⇒ᵇ-intro (evalAt (□ (A ⇒ ○ A)) pos)
             (evalAt A pos ⇒ᵇ evalAt (□ A) pos)
             (λ e1 -> ⇒ᵇ-intro (evalAt A pos)
                               (evalAt (□ A) pos) (body e1))
    where
      body : evalAt (□ (A ⇒ ○ A)) pos ≡ true
          -> evalAt A pos ≡ true
          -> evalAt (□ A) pos ≡ true
      body e1 e2 =
        eval□-intro A pos (orbit-all loop (λ r -> evalAt A r ≡ true) pos along)
        where
          along : (t : Nat) -> evalAt A (posIter loop pos t) ≡ true
          along zero    = e2
          along (suc t) =
            ⇒ᵇ-mp (evalAt A (posIter loop pos t))
                  (evalAt A (posIter loop pos (suc t)))
                  (eval□-true (A ⇒ ○ A) pos e1 (posIter loop pos t)
                              (iter∈orbit loop pos t))
                  (along t)

  ------------------------------------------------------------------------
  -- Soundness

  sound : {C : Formula} -> ⊢ C
       -> (pos : Pos) -> evalAt C pos ≡ true

  sound (k□ {A} {B}) pos = k□Sound A B pos

  -- both sides are evalAt A (nextPos pos) ⇒ᵇ evalAt B (nextPos pos)
  sound (k○ {A} {B}) pos =
    ⇒ᵇ-refl (evalAt A (nextPos loop pos) ⇒ᵇ
             evalAt B (nextPos loop pos))

  sound (exp {A}) pos = expSound A pos

  sound (ind {A}) pos = indSound A pos

  -- ○ ¬ A and ¬ ○ A evaluate to the same Boolean, so both halves of
  -- the biconditional are z ⇒ᵇ z
  sound (lin {A}) pos =
    eval∧-intro (○ ¬ A ⇒ ¬ ○ A) (¬ ○ A ⇒ ○ ¬ A) pos
          (⇒ᵇ-refl (¬ᵇ evalAt A (nextPos loop pos)))
          (⇒ᵇ-refl (¬ᵇ evalAt A (nextPos loop pos)))

  -- (UExp): after unfolding, both halves are r ⇒ᵇ r.
  sound (uexp {A} {B}) pos =
    subst (λ u -> (u ⇒ᵇ r) ∧ᵇ (r ⇒ᵇ u) ≡ true) (sym (evalU-unfold A B pos))
          (∧ᵇ-intro (r ⇒ᵇ r) (r ⇒ᵇ r) (⇒ᵇ-refl r) (⇒ᵇ-refl r))
    where
      r : Bool
      r = evalAt B pos ∨ᵇ evalAt A pos ∧ᵇ evalAt (A U B) (nextPos loop pos)

  -- (UEv): a true scan meets B on the orbit, where ¬ B fails.
  sound (uev {A} {B}) pos =
    ⇒ᵇ-intro (evalAt (A U B) pos) (evalAt (¬ □ ¬ B) pos) λ e ->
      byWitness (untilList-true⁻ (evalAt A) (evalAt B) (orbit loop pos) e)
    where
      byWitness : (∃[ q ∈ orbit loop pos ] evalAt B q ≡ true)
               -> evalAt (¬ □ ¬ B) pos ≡ true
      byWitness (q , m , eq) =
        cong ¬ᵇ_ (all-false-intro (evalAt (¬ B)) (orbit loop pos) (q , m , cong ¬ᵇ_ eq))

  -- (PC): evalAt is DEFINED by the Boolean connectives at the formula
  -- connectives, so it is one of the readings a Tautology is true under.
  sound (pc {C} t) pos =
    tautologyHolds (λ X -> evalAt X pos) refl refl (λ X -> refl)
                   (λ X Y -> refl) (λ X Y -> refl) (λ X Y -> refl) C t

  sound (mp {A} {B} d e) pos =
    ⇒ᵇ-mp (evalAt A pos) (evalAt B pos)
             (sound d pos)
             (sound e pos)

  sound (gen {A} d) pos =
    eval□-intro A pos (λ q m -> sound d q)
