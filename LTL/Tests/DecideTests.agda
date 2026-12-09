{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.Tests.DecideTests -- what decide answers on small formulas, checked
-- by refl: the certificates of the search, the verdicts, the size of a
-- derivation, the exact lassos of countermodels and the values of formulas
-- along them, and the Boolean answer of decideCorrect.  Each check is named
-- for its formula, then what it shows.

module LTL.Tests.DecideTests where

open import LTL.8-Procedures.Everything
open import LTL.9-Display.Inspect
open import LTL.8-Procedures.Correct
open import LTL.Tests.Formulas
open import LTL.Tests.Readouts
import LTL.Statement as S

------------------------------------------------------------------------
-- The graph search

-- The certificates, as removal orders.  For benAri Ust has one state, a
-- sink, so only sinkStep runs.  For bnb one state is a sink and leaves
-- first; what remains is a block whose eventuality is unfulfillable,
-- refuted by blockRef with one invariant.

benAri-certificate : sccShape benAri ≡ removedSink ∷ emptied ∷ []
benAri-certificate = refl

bnb-certificate : sccShape bnb ≡ removedSink ∷ removedUnfair ∷ emptied ∷ []
bnb-certificate = refl

-- and the positive side: ◇ p is satisfiable, so its state set has a fair
-- component.

◇p-fair : isInl (sccGraph ◇p) ≡ true
◇p-fair = refl

------------------------------------------------------------------------
-- Derivations

-- benAri and bnb are valid: the answer is a derivation.  Both derivations
-- are built, so the search, certFold, sinkStep and blockStep all run.

benAri-verdict : isProof (decide benAri) ≡ true
benAri-verdict = refl

benAri-proof : ⊢ benAri
benAri-proof = proofFrom (decide benAri) refl

bnb-verdict : isProof (decide bnb) ≡ true
bnb-verdict = refl

bnb-proof : ⊢ bnb
bnb-proof = proofFrom (decide bnb) refl

-- The certificates are short.  For axT,  □ p ⇒ p , Ust (¬ axT) is empty, so
-- the derivation is the closing pc node (closePC), which ends in Q itself,
-- with the state condition discharged (its own pc node, with its one
-- instance by □Elim); the refutation of beta [], that is ¬ ⊥, has no
-- premises and is merged into it (mergePC): 7 constructors, 3 of them pc
-- nodes.

axT-size : derivSize (proofFrom (decide axT) refl)
           ∷ derivPC (proofFrom (decide axT) refl)
           ∷ [] ≡ 7 ∷ 3 ∷ []
axT-size = refl

------------------------------------------------------------------------
-- Countermodels

-- ◇ p is not valid, and the answer is a lasso.  The procedure runs on
-- ¬ ◇ p = ¬ ¬ □ ¬ p , whose atoms are  □ ¬ p , p .  The countermodel is the
-- state  1 0  (□ ¬ p holds, p fails) looping to itself: p false forever.  The
-- stem is empty and the cycle is that state alone, which already meets the
-- one eventuality's fairness set, so no leg is added.

◇p-state : Val (¬ ◇p)
◇p-state = true ▸ false ▸ ∅

◇p-verdict : isProof (decide ◇p) ≡ false
◇p-verdict = refl

-- The countermodel itself; refl says the procedure answered with one.

◇p-countermodel : Countermodel ◇p
◇p-countermodel = countermodelFrom (decide ◇p) refl

◇p-lasso : cmLasso ◇p ◇p-countermodel ≡ (◇p-state , [] , ◇p-state ∷ [])
◇p-lasso = refl

◇p-shape : cmShape ◇p ◇p-countermodel ≡ (0 , 1)
◇p-shape = refl

-- p fails at every stage, and so does ◇ p, the formula decided.  cmTrace uses
-- the evaluation that LTL.8-Procedures.Correct carries over to Statement's
-- semantics, so ◇p-trace and ◇p-underivable are the same fact from two ends.

◇p-trace-p : cmTrace ◇p ◇p-countermodel pv 4 ≡ false ∷ false ∷ false ∷ false ∷ []
◇p-trace-p = refl

◇p-trace : cmTrace ◇p ◇p-countermodel ◇p 2 ≡ false ∷ false ∷ []
◇p-trace = refl

◇p-underivable : ⊢ ◇p -> Empty
◇p-underivable = cmUnderivable ◇p ◇p-countermodel

-- axK2 =  □ (p ∨ q) ⇒ □ p ∨ □ q  is not valid (its state space is checked
-- in LTL.Tests.StateTests, ¬axK2-sizes).
--
-- Writing a state as the pair (p , q) (the other bits are determined), the
-- run is
--
--   (0,1)  ->  (1,0)  ->  (1,1)  ->  (1,1)  ->  ...
--
-- so p or q holds at every stage, while p fails at stage 0 and q at stage 1.
-- The cycle is the state where both hold.

-- q, not p
axK2-q : Val (¬ axK2)
axK2-q = true ▸ false ▸ true ▸ false ▸ false ▸ ∅

-- p, not q, and p forever
axK2-p : Val (¬ axK2)
axK2-p = true ▸ true ▸ false ▸ true ▸ false ▸ ∅

-- p and q, both forever
axK2-pq : Val (¬ axK2)
axK2-pq = true ▸ true ▸ true ▸ true ▸ true ▸ ∅

axK2-verdict : isProof (decide axK2) ≡ false
axK2-verdict = refl

axK2-countermodel : Countermodel axK2
axK2-countermodel = countermodelFrom (decide axK2) refl

axK2-lasso : cmLasso axK2 axK2-countermodel ≡ (axK2-q , axK2-p ∷ axK2-pq ∷ [] , axK2-pq ∷ [])
axK2-lasso = refl

axK2-trace-p : cmTrace axK2 axK2-countermodel pv 4 ≡ false ∷ true ∷ true ∷ true ∷ []
axK2-trace-p = refl

axK2-trace-q : cmTrace axK2 axK2-countermodel qv 4 ≡ true ∷ false ∷ true ∷ true ∷ []
axK2-trace-q = refl

------------------------------------------------------------------------
-- Until: the three valid targets get derivations, and the invalid converse
-- of uEv a lasso.

uEv-verdict : isProof (decide uEv) ≡ true
uEv-verdict = refl

uMono-verdict : isProof (decide uMono) ≡ true
uMono-verdict = refl

uUnfold-verdict : isProof (decide uUnfold) ≡ true
uUnfold-verdict = refl

uConv-verdict : isProof (decide uConv) ≡ false
uConv-verdict = refl

uConv-countermodel : Countermodel uConv
uConv-countermodel = countermodelFrom (decide uConv) refl

-- On the countermodel neither p nor q holds at time 0 and both at time 1,
-- so p U q fails at time 0 and holds at time 1, while ◇ q holds at 0.

uConv-trace : cmTrace uConv uConv-countermodel pv 2
            ∷ cmTrace uConv uConv-countermodel qv 2
            ∷ cmTrace uConv uConv-countermodel (pv U qv) 2
            ∷ cmTrace uConv uConv-countermodel (◇ qv) 1
            ∷ [] ≡ (false ∷ true ∷ []) ∷ (false ∷ true ∷ []) ∷ (false ∷ true ∷ [])
                 ∷ (true ∷ []) ∷ []
uConv-trace = refl

------------------------------------------------------------------------
-- LTL.8-Procedures.Correct

-- The Boolean answer of the DecisionProcedure: axT and uEv are valid, ◇ p
-- and uConv are not.

correct-answers :
  S.DecisionProcedure.decideValid decideCorrect axT
  ∷ S.DecisionProcedure.decideValid decideCorrect ◇p
  ∷ S.DecisionProcedure.decideValid decideCorrect uEv
  ∷ S.DecisionProcedure.decideValid decideCorrect uConv
  ∷ [] ≡ true ∷ false ∷ true ∷ false ∷ []
correct-answers = refl
