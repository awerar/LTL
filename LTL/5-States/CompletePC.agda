{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.CompletePC -- the pc nodes about beta, and the end of every
-- derivation:
--
--   betaElimPC  (L5): from chi w ⇒ C for each w in ws, beta ws ⇒ C;
--   closePC     from a refutation of beta of a list holding Ust, ¬ P, or
--               any C that ¬ P implies.
--
-- Each is one pc node, with its premises discharged by modus ponens.
-- closePC is state completeness relativised to Ust: a state containing P
-- lies in Ust (LTL.5-States.Taut's tautClose), so refuting all of Ust
-- refutes P.  Its premises are the state condition, discharged by its
-- derivation (stateConditionDerivable), and the refutation.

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

------------------------------------------------------------------------
-- The end of the derivation: a refutation of beta of a list holding Ust
-- refutes P, and so proves any C that ¬ P implies (Q from ¬ ¬ Q, with no
-- line for ¬ ¬ Q).  One pc node, then one modus ponens against the state
-- condition and one against the refutation.

closePC : (Xs : List Val) -> (∀[ z ∈ Ust ] z ∈ Xs) -> (C : Formula)
       -> Tautology (¬ P ⇒ C) -> ⊢ ¬ (beta Xs) -> ⊢ C
closePC Xs cover C into r =
  mp (mp (pc (tautClose Xs cover C into)) stateConditionDerivable) r
