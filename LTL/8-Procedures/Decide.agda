{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.8-Procedures.Decide -- the decision procedure:
--
--   decide : (Q : Formula) -> ⊢ Q ⊎ LassoCountermodel Q
--
-- It searches Ust (¬ Q) for a fair component (sccGraph).  A certificate gives
-- a derivation (provableSCC).  A fair component gives a countermodel,
-- in three steps:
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
open import LTL.5-States.Taut            (¬ Q) using (tautProj)
open import LTL.5-States.State           (¬ Q)
open import LTL.5-States.StateGraph      (¬ Q)
open import LTL.5-States.Closure         (¬ Q)
open import LTL.5-States.CompletePC      (¬ Q)
open import LTL.5-States.Eventuality     (¬ Q)
open import LTL.6-Countermodel.Lasso     (¬ Q)
open import LTL.6-Countermodel.Hintikka  (¬ Q)
open import LTL.7-SCC.SccExtract         (¬ Q)
open import LTL.7-SCC.SccSeed            (¬ Q)
open import LTL.8-Procedures.Answer using (LassoCountermodel; countermodel)

------------------------------------------------------------------------
-- The derivation of Q.  A state outside Ust cannot contain ¬ Q (by
-- ustSeed), so chi_w ⇒ Q is a tautology and one pc node.  A state inside is
-- refuted by the certificate.  State completeness, over allStates, then gives
-- Q.

provableEachSCC : Cert evPreds Ust
               -> ∀[ w ∈ allStates ] ⊢ (chi w) ⇒ Q
provableEachSCC c w m = byPosition
  where
    -- w does not contain ¬ Q, so it reads Q as true, and chi_w ⇒ Q is
    -- tautProj at Q: one pc node
    fromR : holdsIn w (¬ Q) ≡ false -> ⊢ (chi w) ⇒ Q
    fromR ev =
      pcTaut (subst (λ b -> isTaut ((chi w) ⇒ (lit Q b)) ≡ true)
                    (¬ᵇ-false (holdsIn w Q) ev)
                    (tautProj w (there (sub-self Q))))

    byPosition : ⊢ (chi w) ⇒ Q
    byPosition with w ∈ᵛ Ust in ec
    ... | false =
      fromR (refuteTrue (holdsIn w (¬ Q)) λ ed ->
               ∈ᵛ-false Ust w ec (ustSeed m ed))
    ... | true = mp ¬Elim (ustCertRefuted c w (∈ᵛ-sound Ust w ec))

provableSCC : Cert evPreds Ust -> ⊢ Q
provableSCC c =
  mp (betaElimPC allStates (provableEachSCC c)) stateCompletePC

------------------------------------------------------------------------
-- A countermodel from a lasso.
--
-- v0 contains ¬ Q, so it does not contain Q (holdsIn reads ¬ as ¬ᵇ); Hintikka's
-- lemma at stage 0 transfers that to the evaluation.

buildCountermodel : {v0 : Val} -> v0 ∈ Ust -> Lasso v0 -> holdsIn v0 (¬ Q) ≡ true
       -> LassoCountermodel Q
buildCountermodel {v0} mv0 l ev = countermodel v0 l evalFalse
  where
    evalFalse : eval l Q 0 ≡ false
    evalFalse = trans (sym (hintikkaStart mv0 l Q (there (sub-self Q))))
                      (¬ᵇ-true (holdsIn v0 Q) ev)

-- A fair circuit through r, reached from a state s containing ¬ Q, is a fair
-- loop from s, and so a countermodel.

fairCountermodel : FairIn evPreds Ust -> LassoCountermodel Q
fairCountermodel (fairIn r c) =
  buildCountermodel seedIn (fairLoop r reaches c) seedInSeeds
  where open Seeded (ustSeedTo r (loopBase (Circuit.loop c)))

------------------------------------------------------------------------
-- The decision: the search's certificate gives a derivation, its fair
-- component a countermodel.

decide : ⊢ Q ⊎ LassoCountermodel Q
decide with sccGraph
... | inl fair = inr (fairCountermodel fair)
... | inr cert = inl (provableSCC cert)
