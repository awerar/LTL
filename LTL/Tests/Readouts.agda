{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.Tests.Readouts -- results read as plain data, so that one refl
-- checks them: a certificate as the kinds of its steps, and a countermodel
-- as its start, stem and cycle.
--
-- Off the proof path: the procedure never looks at these.  FairGraph is
-- opened unapplied, so certShape reads its graph off the Cert and CertStep
-- does not depend on it: the shapes of two graphs have the same type, and
-- LTL.Tests.GraphTests uses certShape at Nat.

module LTL.Tests.Readouts where

open import LTL.1-Lib.Prelude
open import LTL.1-Lib.DecEq using (DecEq)
open import LTL.1-Lib.Subsets using (Subset)
open import LTL.1-Lib.FairGraph using (Cert; cNil; cRemove; sink; unfair)
open import LTL.2-Syntax.Formula using (Formula; ¬_)
open import LTL.7-SCC.SccExtract using (sccGraph)
open import LTL.8-Procedures.Everything
  using (Val; Countermodel; module Countermodel)
open import LTL.9-Display.Inspect using (cmStem; cmCycle)

private variable
  Node : Set
  eq   : DecEq Node
  G    : Node -> Node -> Bool
  fs   : List (Subset Node)
  ws   : List Node

------------------------------------------------------------------------
-- Certificates

-- The steps of a certificate, in removal order: one per Reason, then
-- emptied.

data CertStep : Set where
  removedSink removedUnfair emptied : CertStep

certShape : Cert eq G fs ws -> List CertStep
certShape cNil                         = emptied ∷ []
certShape (cRemove _ (sink _) c)       = removedSink ∷ certShape c
certShape (cRemove _ (unfair _ _ _) c) = removedUnfair ∷ certShape c

-- The certificate decide Q derives Q from, as its steps; empty when Q has a
-- countermodel.

sccShape : (Q : Formula) -> List CertStep
sccShape Q = [ (λ fair -> []) , certShape ] (sccGraph (¬ Q))

------------------------------------------------------------------------
-- Countermodels

-- (start , stem , cycle) of a countermodel, so one refl checks the whole
-- lasso.

cmLasso : (Q : Formula) -> Countermodel Q
       -> Val (¬ Q) × List (Val (¬ Q)) × List (Val (¬ Q))
cmLasso Q c = Countermodel.start c , cmStem Q c , cmCycle Q c
