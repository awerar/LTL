{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.9-Display.Trace -- the removals of a certificate one by one, for
-- printing: the states of each, why it goes, the states removed before it,
-- and the pieces of its refutation.
--
-- Off the proof path: decide Q folds the certificate with
-- LTL.7-SCC.SccExtract's certFoldKnown.  certTraced runs the same fold with
-- the same removals (sinkStep, blockStep, firstSink, firstBlock) and notes
-- each, so every derivation a note holds is the one the proof uses.  A
-- P-module, like SccExtract, whose names it reads.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.9-Display.Trace (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.Step P
open import LTL.5-States.StateGraph P
open import LTL.5-States.Closure P
open import LTL.5-States.Eventuality P
open import LTL.7-SCC.SccExtract P

------------------------------------------------------------------------
-- What a note holds: the states of the removal, why it goes, the states
-- removed before it, and the pieces of its refutation, each the derivation
-- the proof uses: its step lemmas, for a block what holds throughout it and
-- what it promises, the refutation, and the derivation of  □ ¬ beta done
-- after it.

data Why : Set where
  isSink   : Why
  promises : Eventuality -> Why

record RemovalNote : Set where
  constructor removalNote
  field
    states     : List Val
    why        : Why
    before     : List Val                -- the states removed before it
    steps      : List StepNote
    outright   : Bool                    -- refuted with no hypothesis
    holds      : Formula                 -- X, for a block (⊥ for a sink)
    keeps      : List (Val × Proved)     -- chi z ⇒ X
    promised   : List (Val × Proved)     -- chi z ⇒ ¬ □ X
    refutation : Proved
    after      : Formula                 -- □ ¬ beta (the states removed so far)
    refutes    : ⊢ after

private
  Traced : Subgraph -> Set
  Traced ws = Known ws × List RemovalNote

  -- what a block keeps and promises, per state
  pieces : (C : List Val) -> Missed C -> List (Val × Proved) × List (Val × Proved)
  pieces C (missedAs e X eachX each¬□) =
    mapIn C (λ z m -> z , _ , eachX z m) , mapIn C (λ z m -> z , _ , each¬□ z m)

  noted : (Zs : List Val) -> Why -> List Val -> Formula
       -> List (Val × Proved) × List (Val × Proved) -> {ws : Subgraph} -> Removal ws
       -> List RemovalNote -> Traced ws
  noted Zs w bef X (ks , ps) (removedWith s sts o r) ns =
    inl s , ns ++ removalNote Zs w bef sts o X ks ps r _ (Removed.refuted s) ∷ []

  doneOf : {ws : Subgraph} -> Known ws -> List Val
  doneOf (inl s) = Removed.done s
  doneOf (inr s) = []

-- The notes, with what is known after the last removal: a printer takes
-- the notes and, by closeKnown, the conclusion from this one fold, so the
-- removals' derivations are built once.  certTrace is the notes alone.
certTraced : Cert evPreds Ust -> Known [] × List RemovalNote
certTraced c = certFold evPreds Traced sinkT blockT c (inr nothingRemoved , [])
  where
    sinkT : (ws : Subgraph) (C : List Val) (x : Val) -> x ∈ ws -> Sink ws x
         -> (∀[ y ∈ C ] y ≡ x) -> Traced ws -> Traced (ws ∖ C)
    sinkT ws C x mx e same (k , ns) =
      noted (x ∷ []) isSink (doneOf k) ⊥ ([] , [])
        ([ (λ s -> sinkStep ws s C x mx e same) , (λ s -> firstSink ws s C x mx e same) ] k)
        ns

    blockT : (ws : Subgraph) (C : List Val) (f : Subset Val) -> f ∈ evPreds -> C ⊆ ws
          -> Closed[ step ▷ ws ] C -> None f C -> Traced ws -> Traced (ws ∖ C)
    blockT ws C f mf cIn cl mis (k , ns) =
      noted C (promises (Missed.promise (missed C f mf mis))) (doneOf k)
        (Missed.X (missed C f mf mis)) (pieces C (missed C f mf mis))
        ([ (λ s -> blockStep ws s C f mf cIn cl mis)
         , (λ s -> firstBlock ws s C f mf cIn cl mis) ] k)
        ns

certTrace : Cert evPreds Ust -> List RemovalNote
certTrace c = snd (certTraced c)
