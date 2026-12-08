{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.8-Procedures.Outline -- a derivation of Q, cut into the parts a
-- reader follows: the state condition, the transition facts, a step lemma
-- per state, one refutation per removal of the certificate, and the
-- conclusion.  Each part lists the derivations it proves, with what they
-- are; LTL.Pretty lays them out in that order, citing what an earlier part
-- proved.
--
-- Off the proof path: nothing here is used by decideCorrect.  The pieces
-- are the very derivations decide Q is built from (the same certificate,
-- step lemmas and facts), so the conclusion's lines cite them.

module LTL.8-Procedures.Outline where

open import LTL.8-Procedures.Everything
open import Agda.Builtin.String using (String)

-- What a derivation in an outline is.
data Role (P : Formula) : Set where
  plain  : Role P
  fact   : FactKind -> Role P             -- a transition fact, and what about
  stepOf : Val P -> Role P                -- the step lemma of a state

record Item (P : Formula) : Set where
  constructor item
  field
    role    : Role P
    formula : Formula
    proof   : ⊢ formula

data Heading (P : Formula) : Set where
  stateConditionH factsH stepsH conclusionH : Heading P
  removalH : Nat -> List (Val P) -> Why P -> Heading P

record Section (P : Formula) : Set where
  constructor section
  field
    heading : Heading P
    items   : List (Item P)

private
  removals : (P : Formula) -> Nat -> List (RemovalNote P) -> List (Section P)
  removals P k []       = []
  removals P k (n ∷ ns) =
    section (removalH k (RemovalNote.states n) (RemovalNote.why n))
            (item plain _ (RemovalNote.refutes n) ∷ [])
    ∷ removals P (suc k) ns

  asItem : (P : Formula) -> FactNote P -> Item P
  asItem P (factNote k F d) = item (fact k) F d

-- The outline of the derivation of Q from a certificate for Ust (¬ Q).

outline : (Q : Formula) -> Cert (¬ Q) (evPreds (¬ Q)) (Ust (¬ Q)) -> List (Section (¬ Q))
outline Q c = over (Ust (¬ Q))
  where
    -- the states of Ust, computed once
    over : List (Val (¬ Q)) -> List (Section (¬ Q))
    over us =
      section stateConditionH (item plain _ (stateConditionDerivable (¬ Q)) ∷ [])
      ∷ section factsH (concatMap (λ v -> map (asItem (¬ Q)) (factNotes (¬ Q) v)) us)
      ∷ section stepsH (map (λ v -> item (stepOf v) _ (stepLemma (¬ Q) v)) us)
      ∷ removals (¬ Q) 1 (certTrace (¬ Q) c)
      ++ section conclusionH (item plain Q (provableSCC Q c) ∷ []) ∷ []
