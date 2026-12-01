{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.6-Countermodel.Walk -- fulfilment of an eventuality along a walk of
-- the state graph.
--
-- A walk is a Trail of the state graph (LTL.5-States.StateGraph):
--
--   Trail v zs x   --  v -> zs_1 -> ... -> zs_n = x
--
-- and that its states lie in a set us is the separate fact  zs ⊆ us .
--
-- The one lemma is trailPersist: along a walk, an eventuality pending at the
-- start is either fulfilled, A failing at a state visited, or still pending
-- at the end.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.6-Countermodel.Walk (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.State P
open import LTL.5-States.Step P
open import LTL.5-States.StateGraph P using (Trail; tNil; tCons)

------------------------------------------------------------------------
-- Persistence along a walk.  If □ A is pending at v then, walking to x,
-- either A fails somewhere on the way (the eventuality is fulfilled) or □ A
-- is still pending at x.  Each step is `persist`, i.e. (T3).

trailPersist : (A : Formula) -> A ∈ boxes
            -> {v : Val} {zs : List Val} {x : Val} -> Trail v zs x
            -> holdsIn v (□ A) ≡ false
            -> (∃[ z ∈ v ∷ zs ] holdsIn z A ≡ false) ⊎ holdsIn x (□ A) ≡ false
trailPersist A mb tNil e = inr e
trailPersist A mb (tCons {v} {w} {zs} {x} st wk) e with holdsIn v A in ea
... | false = inl (v , here , ea)
... | true  =
  [ (λ f -> inl (there-∃ f)) , inr ]
    (trailPersist A mb wk (persist v w A mb st e ea))
