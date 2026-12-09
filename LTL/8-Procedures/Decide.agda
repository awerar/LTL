{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.8-Procedures.Decide -- the decision procedure:
--
--   decide : (Q : Formula) -> ⊢ Q ⊎ Countermodel Q
--
-- It searches Ust (¬ Q) for a fair component (sccGraph).  A certificate gives
-- a derivation (provableSCC).  A fair component gives a countermodel,
-- in two steps:
--
--   1. ustSeedTo: the component's representative is reached from a state s
--      containing ¬ Q.  Stem and circuit form a FairLoop from s, which is
--      what a Lasso is.
--   2. buildCountermodel: Hintikka's lemma at stage 0.
--
-- The search runs on all of Ust (¬ Q), not from one vertex, because the
-- certificate has to cover every state.
--
-- Everything here is about one input Q, so Q is the module parameter and the
-- P-modules are opened at P = ¬ Q.  Outside, decide Q and provableSCC Q read
-- as usual; LTL.8-Procedures.Everything re-exports this module with the rest.

open import LTL.2-Syntax.Formula using (Formula; ¬_)

module LTL.8-Procedures.Decide (Q : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation       (¬ Q)
open import LTL.5-States.State           (¬ Q)
open import LTL.5-States.StateGraph      (¬ Q)
open import LTL.5-States.Closure         (¬ Q)
open import LTL.5-States.Eventuality     (¬ Q)
open import LTL.6-Countermodel.Lasso     (¬ Q)
open import LTL.6-Countermodel.Hintikka  (¬ Q)
open import LTL.7-SCC.SccExtract         (¬ Q)

open import LTL.8-Procedures.Answer using (Countermodel; countermodel)

------------------------------------------------------------------------
-- The derivation of Q: the certificate refutes ¬ Q (certRefutesP), and
-- double negation gives Q, in the closing pc node itself.  mergePC folds
-- the pc nodes with no premises into the ones using them.  provableKnown
-- concludes from what the certificate's fold knows at its end, for a
-- printer that has the fold already (LTL.9-Display.Trace's certTraced).

provableKnown : Known [] -> ⊢ Q
provableKnown k = mergePC (closeKnown Q (dneTaut {Q}) k)

provableSCC : Cert evPreds Ust -> ⊢ Q
provableSCC c = provableKnown (certFoldKnown Ust c (inr nothingRemoved))

------------------------------------------------------------------------
-- A countermodel from a lasso.
--
-- v0 contains ¬ Q, so it does not contain Q (holdsIn reads ¬ as ¬ᵇ); Hintikka's
-- lemma at stage 0 transfers that to the evaluation.

buildCountermodel : {v0 : Val} -> v0 ∈ Ust -> Lasso v0 -> holdsIn v0 (¬ Q) ≡ true
                 -> Countermodel Q
buildCountermodel {v0} mv0 l ev = countermodel v0 l qFalse
  where
    qFalse : eval l Q 0 ≡ false
    qFalse = trans (sym (hintikkaStart mv0 l Q (there (sub-self Q))))
                   (¬ᵇ-true (holdsIn v0 Q) ev)

-- A fair circuit through r, reached from a state s containing ¬ Q, is a fair
-- loop from s, and so a countermodel.

fairCountermodel : FairIn evPreds Ust -> Countermodel Q
fairCountermodel (fairIn r c) =
  buildCountermodel seedIn (fairLoop r reaches c) seedInSeeds
  where open Seeded (ustSeedTo r (loopBase (Circuit.loop c)))

------------------------------------------------------------------------
-- The decision: the search's certificate gives a derivation, its fair
-- component a countermodel.

decide : ⊢ Q ⊎ Countermodel Q
decide with sccGraph
... | inl fair = inr (fairCountermodel fair)
... | inr cert = inl (provableSCC cert)
