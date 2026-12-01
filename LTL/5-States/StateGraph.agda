{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.StateGraph -- the state graph: LTL.1-Lib.Graph and
-- LTL.1-Lib.FairGraph at the edge test step.
--
-- This is the one application of the graph layer, and it re-exports both
-- modules, so every P-module that works with the graph shares its names:
-- the successors of v inside us are  outs us v , a successor-free state is
-- Sink us v , walks are  Trail v zs w , and the search's answers are
-- Cert fs ws  and  FairIn ws fs .  An importer outside, opening it
-- unapplied, gets  outs P us v ,  Cert P fs ws , ...

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.StateGraph (P : Formula) where

open import LTL.5-States.Valuation P using (valEq)
open import LTL.5-States.Step P using (step)
import LTL.1-Lib.Graph as Graph
import LTL.1-Lib.FairGraph as FairGraph

open Graph valEq step public
open FairGraph valEq step public
