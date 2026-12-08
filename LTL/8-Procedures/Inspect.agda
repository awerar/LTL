{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.8-Procedures.Inspect -- looking inside an answer of the decision
-- procedure: the shape of a lasso countermodel, the truth values of a formula
-- along its run, and the size of a derivation.
--
-- None of this is on the proof of decideCorrect; LTL.Pretty, the tests and
-- the benchmarks use it.  Names starting with cm (cmRest, cmTrace, ...) are
-- about countermodels.

module LTL.8-Procedures.Inspect where

open import LTL.8-Procedures.Answer
open import LTL.5-States.Valuation using (Val; stretchStates)
open import LTL.6-Countermodel.Lasso

------------------------------------------------------------------------
-- The states of a countermodel

-- The states after the start: the stem followed by the cycle (see cmShape).
cmRest : (Q : Formula) -> Countermodel Q -> List (Val (¬ Q))
cmRest Q c = lassoRest (¬ Q) (Countermodel.lasso c)

-- The stem alone: the states after the start and before the cycle.
cmStem : (Q : Formula) -> Countermodel Q -> List (Val (¬ Q))
cmStem Q c = lassoStem (¬ Q) (Countermodel.lasso c)

-- The states of the cycle, which the run repeats forever.
cmCycle : (Q : Formula) -> Countermodel Q -> List (Val (¬ Q))
cmCycle Q c = stretchStates (¬ Q) (lassoLoop (¬ Q) (Countermodel.lasso c))

------------------------------------------------------------------------
-- Looking at a derivation.  One pass over the tree counts the nodes, and how
-- many are modus ponens, generalisation, (Ind) and (PC).  (Ind) enters through
-- the block case (blockRef: the invariant, and □ □ of the boxed hypothesis)
-- and through (T3) (expConv).

record DerivCounts : Set where
  constructor counts
  field
    size mps gens inds pcs : Nat

derivCounts : {A : Formula} -> ⊢ A -> DerivCounts
derivCounts k□       = counts 1 0 0 0 0
derivCounts k○       = counts 1 0 0 0 0
derivCounts exp      = counts 1 0 0 0 0
derivCounts ind      = counts 1 0 0 1 0
derivCounts lin      = counts 1 0 0 0 0
derivCounts uexp     = counts 1 0 0 0 0
derivCounts uev      = counts 1 0 0 0 0
derivCounts (pc e)   = counts 1 0 0 0 1
derivCounts (mp d e) =
  counts (suc (size a + size b)) (suc (mps a + mps b)) (gens a + gens b)
         (inds a + inds b) (pcs a + pcs b)
  where
    open DerivCounts
    a = derivCounts d
    b = derivCounts e
derivCounts (gen d)  = counts (suc size) mps (suc gens) inds pcs
  where open DerivCounts (derivCounts d)

derivSize derivPC : {A : Formula} -> ⊢ A -> Nat
derivSize d = DerivCounts.size (derivCounts d)
derivPC   d = DerivCounts.pcs  (derivCounts d)

------------------------------------------------------------------------
-- Looking at a countermodel: the truth value of a chosen formula at each stage
-- of the run, by eval of LTL.6-Countermodel.Lasso.  The formula is arbitrary,
-- since evalAt is total on all formulas.

cmEval : (Q : Formula) -> Countermodel Q -> Formula -> Nat -> Bool
cmEval Q c A i = eval (¬ Q) lasso A i
  where open Countermodel c

-- The values of A at the n stages i, i+1, ..., i+n-1.

cmFrom : (Q : Formula) -> Countermodel Q -> Formula -> Nat -> Nat -> List Bool
cmFrom Q c A i zero    = []
cmFrom Q c A i (suc n) = cmEval Q c A i ∷ cmFrom Q c A (suc i) n

-- The values of A at stages 0, ..., n-1 of the run.

cmTrace : (Q : Formula) -> Countermodel Q -> Formula -> Nat -> List Bool
cmTrace Q c A = cmFrom Q c A zero

-- The shape of the lasso: its run is the start followed by cmRest, whose tail
-- is the cycle, so the stem has |cmRest| - |cmCycle| states (none when the two
-- agree) and the run is periodic from stage  1 + |cmRest| - |cmCycle|  on,
-- with period |cmCycle|.

cmShape : (Q : Formula) -> Countermodel Q -> Nat × Nat
cmShape Q c = length (cmRest Q c) , length (cmCycle Q c)
