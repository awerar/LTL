{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.CompletePC -- the pc nodes about beta, and the end of every
-- derivation:
--
--   betaElimPC  (L5): from chi w ⇒ C for each w in ws, beta ws ⇒ C;
--   betaIntro   chi w ⇒ beta ws for w in ws;
--   ¬Beta       from ¬ chi w for each w in ws, ¬ beta ws;
--   closePC     from refutations of blocks covering Ust, ¬ P.
--
-- Each is one pc node (¬Beta two), with its premises discharged by modus
-- ponens.
-- closePC is state completeness relativised to Ust: a state containing P
-- lies in Ust (LTL.5-States.Taut's tautClose), so refuting Ust block by
-- block refutes P.  Its premises are the state condition, discharged by
-- its derivation (stateConditionDerivable), and the block refutations.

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
-- betaElimPC is one pc node and n modus ponens (mpChain), each premise
-- chi w ⇒ C read back to its w.

betaElimPC : {C : Formula} (ws : List Val)
          -> (∀[ w ∈ ws ] ⊢ (chi w) ⇒ C)
          -> ⊢ (beta ws) ⇒ C
betaElimPC {C} ws h =
  mpChain (map (λ D -> D ⇒ C) (map chi ws)) each (pc (taut⋁Elim (map chi ws) C))
  where
    each : ∀[ X ∈ map (λ D -> D ⇒ C) (map chi ws) ] ⊢ X
    each X m with ∈-map⁻ (λ D -> D ⇒ C) (map chi ws) m
    ... | D , mD , refl with ∈-map⁻ chi ws mD
    ...   | w , mw , refl = h w mw

-- The other direction: chi w is a disjunct of beta ws.

betaIntro : (ws : List Val) -> ∀ⁱ[ w ∈ ws ] ⊢ (chi w) ⇒ (beta ws)
betaIntro ws m = pc (taut⋁Intro (map chi ws) (∈-map⁺ chi m))

-- Refuting every disjunct refutes beta: beta ws implies its own negation.

¬Beta : (ws : List Val) -> (∀[ w ∈ ws ] ⊢ ¬ (chi w)) -> ⊢ ¬ (beta ws)
¬Beta ws h = ¬Intro (betaElimPC ws (λ w m -> mp ¬Elim (h w m)))

------------------------------------------------------------------------
-- The end of the derivation.  A refuted block: a list C of states with a
-- refutation of beta of its part in Ust.  Blocks covering Ust refute P.

RefutedBlock : Set
RefutedBlock = Σ[ C ∈ List Val ] ⊢ ¬ (beta (C ∩ˡ Ust))

-- One pc node, then one modus ponens against the state condition and one per
-- block, against its refutation.

closePC : (bs : List RefutedBlock)
       -> (∀[ z ∈ Ust ] ∃[ b ∈ bs ] z ∈ fst b)
       -> ⊢ ¬ P
closePC bs cover =
  mpChain (map (λ C -> ¬ beta (C ∩ˡ Ust)) (map fst bs)) each
          (mp (pc (tautClose (map fst bs) cover')) stateConditionDerivable)
  where
    each : ∀[ X ∈ map (λ C -> ¬ beta (C ∩ˡ Ust)) (map fst bs) ] ⊢ X
    each X m with ∈-map⁻ (λ C -> ¬ beta (C ∩ˡ Ust)) (map fst bs) m
    ... | C , mC , refl with ∈-map⁻ fst bs mC
    ...   | (C' , r) , mb , refl = r

    cover' : ∀[ z ∈ Ust ] ∃[ C ∈ map fst bs ] z ∈ C
    cover' z m with cover z m
    ... | b , mb , zb = fst b , ∈-map⁺ fst mb , zb
