{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.CompletePC -- the pc nodes about beta, and the end of every
-- derivation:
--
--   betaElimPC  (L5): from chi w ⇒ C for each w in ws, beta ws ⇒ C;
--   betaIntro   chi w ⇒ beta ws for w in ws;
--   ¬Beta       from ¬ chi w for each w in ws, ¬ beta ws;
--   closePC     from refutations of blocks covering Ust, ¬ P.
--
-- Each is one pc node, with its premises discharged by modus ponens.
-- closePC is state completeness relativised to Ust: a state containing P
-- lies in Ust (LTL.5-States.Taut's tautClose), so refuting Ust block by
-- block refutes P.  Its premises are the state instances, each discharged
-- by its derivation (instanceDerivable, through mpChain), and the block
-- refutations.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.CompletePC (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.State P
open import LTL.5-States.Closure P using (Ust)
open import LTL.5-States.Taut P

------------------------------------------------------------------------
-- (L5) as one pc node.  The implication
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
betaIntro ws m = pcTaut (taut⋁Intro (map chi ws) (∈-map⁺ chi m))

-- Refuting every disjunct refutes beta: beta ws implies its own negation.

¬Beta : (ws : List Val) -> (∀[ w ∈ ws ] ⊢ ¬ (chi w)) -> ⊢ ¬ (beta ws)
¬Beta ws h = ¬Intro (betaElimPC ws (λ w m -> mp ¬Elim (h w m)))

------------------------------------------------------------------------
-- The end of the derivation.  A refuted block: a list C of states with a
-- refutation of beta of its part in Ust.  Blocks covering Ust refute P.

RefutedBlock : Set
RefutedBlock = Σ[ C ∈ List Val ] ⊢ ¬ (beta (C ∩ˡ Ust))

-- One modus ponens per premise of a chain, left to right, each against its
-- derivation: a chain rather than a conjunction, so each premise costs one
-- node.

mpChain : (Xs : List Formula) {C : Formula}
       -> (∀[ X ∈ Xs ] ⊢ X) -> ⊢ ⇒List Xs C -> ⊢ C
mpChain []       h d = d
mpChain (X ∷ Xs) h d = mpChain Xs (λ Y m -> h Y (there m)) (mp d (h X here))

-- One modus ponens per block, against its refutation.

mpBlocks : (bs : List RefutedBlock) {C : Formula}
        -> ⊢ ⇒List (map (λ C -> ¬ beta (C ∩ˡ Ust)) (map fst bs)) C -> ⊢ C
mpBlocks []             d = d
mpBlocks ((C , r) ∷ bs) d = mpBlocks bs (mp d r)

closePC : (bs : List RefutedBlock)
       -> (∀[ z ∈ Ust ] ∃[ b ∈ bs ] z ∈ fst b)
       -> ⊢ ¬ P
closePC bs cover =
  mpBlocks bs (mpChain stateInstances instanceDerivable
                       (pcTaut (tautClose (map fst bs) cover')))
  where
    cover' : ∀[ z ∈ Ust ] ∃[ C ∈ map fst bs ] z ∈ C
    cover' z m with cover z m
    ... | b , mb , zb = fst b , ∈-map⁺ fst mb , zb
