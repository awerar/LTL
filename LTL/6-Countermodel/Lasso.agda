{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.6-Countermodel.Lasso -- a fair lasso from v0 is a FairLoop of the
-- state graph (LTL.1-Lib.FairGraph) inside Ust, fair for the sets evPreds;
-- its positions are those of LTL.4-Semantics.Orbit at valuations.
--
-- A position (s , rest) is VALID when rest is a walk from s to r, the base
-- point of the loop, and s ∷ rest lies in Ust.  The position loopPos a loop
-- returns to is valid, and r steps to it (the first edge of the loop's
-- trail); so is the start (v0 , lassoRest), given v0 ∈ Ust.  The successor
-- preserves validity, and the step proof falls out of consuming the Trail
-- constructor: no arithmetic.
--
-- Every walk from a valid position passes through r, so fairness is only
-- needed at r: circuitFair reads, off the circuit's witnesses, a fulfilment
-- on the cycle of every eventuality pending at r.  The fairness sets evPreds
-- are LTL.5-States.Eventuality's.
--
-- The module also applies LTL.4-Semantics.OrbitEval at valuations and
-- re-exports it, so evalAt and eval read formulas on these lassos.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.6-Countermodel.Lasso (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.State P
open import LTL.5-States.Step P
open import LTL.5-States.Closure P
open import LTL.5-States.StateGraph P
open import LTL.5-States.Eventuality P
import LTL.4-Semantics.OrbitEval

private variable
  v0 : Val

------------------------------------------------------------------------
-- The lasso: a stem from v0 to r, then a circuit at r meeting every evPred.

Lasso : Val -> Set
Lasso v0 = FairLoop evPreds Ust v0

-- Fairness at the base point r: an eventuality pending there is fulfilled on
-- the cycle.  trailPersist along the cycle's prefix from r to the witness z
-- for evPred ev either fulfils it on the way or leaves it pending at z, where
-- evWitness fulfils it.

circuitFair : {r : Val} (c : Circuit evPreds Ust r)
           -> ∀[ ev ∈ eventualities ] (pending ev r ≡ true
                -> ∃[ z ∈ Loop.cycle (Circuit.loop c) ] fulfilled ev z ≡ true)
circuitFair {r} (circuit (loopBy q qs (tCons e tqs) scy) wit) ev mev pr =
  onW (wit (evPred ev) (∈-evPreds⁺ mev))
  where
    onW : (∃[ z ∈ q ∷ qs ] z ∈ˢ evPred ev) -> ∃[ z ∈ q ∷ qs ] fulfilled ev z ≡ true
    onW (z , mz , ez) = onPrefix (trailTo (tCons e tqs) ⊆-refl mz)
      where
        -- r is on the cycle as its last state, so a fulfilment on the prefix
        -- r ∷ pre is one on the cycle
        onPrefix : Reaches (q ∷ qs) r z -> ∃[ z ∈ q ∷ qs ] fulfilled ev z ≡ true
        onPrefix (reachesBy pre tp spre) =
          [ ∃-⊆ (∷-⊆ (trailEnd tqs) spre)
          , (λ pz -> z , mz , evWitness ev z ez pz) ]
            (trailPersist ev mev tp pr)

------------------------------------------------------------------------
-- Valid positions, relative to the base point of the loop

data ValidPos (r : Val) : Pos -> Set where
  vpos : (s : Val) (rest : List Val)
      -> Trail s rest r -> s ∷ rest ⊆ Ust -> ValidPos r (s , rest)

posIn : {r : Val} {pos : Pos}
     -> ValidPos r pos -> posState pos ∈ Ust
posIn (vpos s rest wk subset) = subset s here

-- The position a loop returns to: its cycle, split at its head as in
-- LTL.Statement's Lasso, which makes nextPos total.  It is valid, and the
-- first edge of the loop's trail is the closing step from r to it.

loopPos : {r : Val} -> Loop Ust r -> Pos
loopPos lp = Loop.first lp , Loop.back lp

loopValid : {r : Val} (lp : Loop Ust r) -> ValidPos r (loopPos lp)
loopValid (loopBy q qs (tCons e t) h) = vpos q qs t h

closingStep : {r : Val} (lp : Loop Ust r) -> step r (posState (loopPos lp)) ≡ true
closingStep (loopBy q qs (tCons e t) h) = e

------------------------------------------------------------------------
-- Validity is preserved along the lasso, hence throughout an orbit.  The
-- module is named, not opened: a user about one loop opens it at that loop
-- (ValidAlong lp), so lp is not repeated at every call.

module ValidAlong {r : Val} (lp : Loop Ust r) where

  private
    loop : Pos
    loop = loopPos lp

  posStep : {pos : Pos} -> ValidPos r pos
         -> ValidPos r (nextPos loop pos) ×
            step (posState pos) (posState (nextPos loop pos)) ≡ true
  posStep (vpos s []       tNil           subset) = loopValid lp , closingStep lp
  posStep (vpos s (w ∷ ws) (tCons st wk) subset) =
    vpos w ws wk (⊆-tail subset) , st

  posIterValid : (pos : Pos) (t : Nat) -> ValidPos r pos
              -> ValidPos r (posIter loop pos t)
  posIterValid pos zero    vp = vp
  posIterValid pos (suc t) vp = fst (posStep (posIterValid pos t vp))

  orbitValid : (pos q : Pos) -> ValidPos r pos -> q ∈ orbit loop pos
            -> ValidPos r q
  orbitValid pos q vp m =
    orbit-all loop (ValidPos r) pos (λ t -> posIterValid pos t vp) q m

------------------------------------------------------------------------
-- The lasso as a Statement lasso reads it: from v0, lassoRest (the stem
-- followed by one turn of the cycle) up to r, then from lassoLoop for ever.

lassoLoop : Lasso v0 -> Pos
lassoLoop l = loopPos (Circuit.loop (FairLoop.fairCircuit l))

-- The stem: the states after v0 up to r.
lassoStem : Lasso v0 -> List Val
lassoStem l = Reaches.via (FairLoop.stem l)

lassoRest : Lasso v0 -> List Val
lassoRest l = lassoStem l ++ Loop.cycle (Circuit.loop (FairLoop.fairCircuit l))

startValid : v0 ∈ Ust -> (l : Lasso v0) -> ValidPos (FairLoop.r l) (v0 , lassoRest l)
startValid mv0 (fairLoop r (reachesBy st ts sst) (circuit (loopBy q qs t h) wit)) =
  vpos _ (st ++ q ∷ qs) (trail++ ts t) (∷-⊆ mv0 (++-⊆ st sst h))

------------------------------------------------------------------------
-- The Boolean evaluation at a position
--
-- A variable is read off the state through holdsIn.  For a variable not in sub
-- P this gives false (readingOf finds no atom for it), so the evaluation is
-- total on all formulas, as soundness needs.

-- a valuation read as an assignment to the variables
assignment : Val -> Nat -> Bool
assignment v n = holdsIn v (var n)

open LTL.4-Semantics.OrbitEval Val assignment public
  using (evalAt; eval□-true; eval□-intro; eval□-false-intro;
         evalU-unfold; evalU-witness)

------------------------------------------------------------------------
-- The evaluation on a lasso, at stage i, iterating the successor from the
-- start

eval : Lasso v0 -> Formula -> Nat -> Bool
eval {v0} l A i = evalAt (lassoLoop l) A (posIter (lassoLoop l) (v0 , lassoRest l) i)
