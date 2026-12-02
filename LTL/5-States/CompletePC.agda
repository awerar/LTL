{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.CompletePC -- state completeness and (L5) with the
-- propositional bookkeeping discharged by (PC).
--
--   stateCompletePC = mpChain boxes (pcTaut tautComplete)
--
-- proves ⊢ beta allStates in  1 + 46 |boxes|  constructors: one pc
-- node, and one modus ponens per argument of □, discharging its state
-- instance □ A ⇒ A by □Elim.
-- The step lemma (LTL.5-States.StepLemma) and provableSCC
-- (LTL.8-Procedures.Decide) use it.  betaElimPC does the same for the
-- elimination of beta over its disjuncts, which closes provableSCC and
-- every refutation of LTL.7-SCC.SccExtract; betaIntro is its converse.
--
-- The tautology is proved by BUILDING the witness state from the reading of
-- the atoms (skelRow, LTL.5-States.Taut), not by selecting it from the
-- disjunction over all valuations, which keeps the side condition small
-- enough to check by refl.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.CompletePC (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.State P
open import LTL.5-States.Taut P

------------------------------------------------------------------------
-- The state instances □ A ⇒ A, one per argument of □, as the premises of an
-- implication chain.  The state condition is the one a truth-table row does
-- not meet for free, since the skeleton reads □ A and A as unrelated atoms.

stateInstances : List Formula
stateInstances = map stateInstance boxes

-- One modus ponens against □Elim per premise, left to right.  A chain
-- rather than a conjunction of the state instances: a conjunction is
-- built by (L2) through ∧Pair, about 239 constructors per instance, while
-- each premise of a chain costs one modus ponens.

mpChain : (As : List Formula) {C : Formula}
       -> ⊢ ⇒List (map stateInstance As) C -> ⊢ C
mpChain []       d = d
mpChain (A ∷ As) d = mpChain As (mp d □Elim)

------------------------------------------------------------------------
-- State completeness.  Fix any reading ρ of the atoms.  The premises say
-- □ B ⇒ B holds under ρ for every □ B in sub P (ReadsAsState), so skelRow
-- is a state and its chi is a true disjunct of beta allStates.  No valuation is
-- enumerated: the reading IS the state.

-- The tautology: the state instances imply beta allStates.

completeFormula : Formula
completeFormula = ⇒List stateInstances (beta allStates)

tautComplete : isTaut completeFormula ≡ true
tautComplete =
  isTaut-complete completeFormula λ ρ ->
    □Chain ρ boxes (beta allStates) (betaSkel ρ)

stateCompletePC : ⊢ beta allStates
stateCompletePC = mpChain boxes (pcTaut tautComplete)

------------------------------------------------------------------------
-- (L5) the same way, rather than derived through caseU at about 426
-- constructors per disjunct.  The implication
--
--     (C1 ⇒ C) ⇒ ... ⇒ (Cn ⇒ C) ⇒ ((C1 ∨ ... ∨ Cn) ⇒ C)
--
-- is a tautology of its skeleton (taut⋁Elim, LTL.2-Syntax.SkelLemmas), so
-- betaElimPC is one pc node and n modus ponens.  mpVals walks the
-- valuations rather than the disjuncts, so no inversion of  map chi  is
-- needed.

mpVals : {C : Formula} (ws : List Val) {Z : Formula}
      -> (∀[ w ∈ ws ] ⊢ (chi w) ⇒ C)
      -> ⊢ ⇒List (map (C ⇐_) (map chi ws)) Z -> ⊢ Z
mpVals []       h d = d
mpVals (w ∷ ws) h d =
  mpVals ws (λ z m -> h z (there m)) (mp d (h w here))

betaElimPC : {C : Formula} (ws : List Val)
          -> (∀[ w ∈ ws ] ⊢ (chi w) ⇒ C)
          -> ⊢ (beta ws) ⇒ C
betaElimPC {C} ws h = mpVals ws h (pcTaut (taut⋁Elim (map chi ws) C))

-- The other direction: chi w is a disjunct of beta ws.

betaIntro : (ws : List Val) -> ∀ⁱ[ w ∈ ws ] ⊢ (chi w) ⇒ (beta ws)
betaIntro ws m = ⋁Intro (map chi ws) (∈-map⁺ chi m)
