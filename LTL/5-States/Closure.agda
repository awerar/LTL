{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Closure -- Ust P, the set of states the searches explore.
--
-- allStates is every state.  The searches are computed, so they run on a
-- smaller set Ust with four properties:
--
--   ustInStates  every member is a state;
--   ustSeed      every state containing P is a member;
--   ustClosed    the successors of a member are members;
--   ustSeedTo    every member is reached, inside Ust, from a member
--                containing P.
--
-- ustClosed lets a refutation of u use all state-successors of u; ustSeed lets
-- a state outside Ust be disposed of without the search, since it cannot
-- contain P; ustSeedTo gives a countermodel a start that contains P.
--
-- Ust is the successor closure of the states containing P, by the growing
-- search closure of the state graph (LTL.5-States.StateGraph) over
-- allStates.  That search GROWS its accumulator, so it recurses on a
-- Finiteᵛ proof rather than a length: the states are a finite set
-- (statesFinite), and allStates lies in it.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.Closure (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.RowFinite using (subsetsFinite)
open import LTL.5-States.State P
open import LTL.5-States.Step P
open import LTL.5-States.StateGraph P
  using (Seeded; seededBy; module ClosureOf; reachesInto)

------------------------------------------------------------------------
-- The pool of the search: the states.  Each round picks a new one, and
-- statesFinite says that cannot go on forever; every set of rows is finite
-- (LTL.5-States.RowFinite), States among them.

statesFinite : Finiteᵛ States
statesFinite = subsetsFinite (atoms P) States

-- Named rather than applied inline: giving filter-prop its list argument
-- against the folded  allStates  keeps the elaborator from unfolding Ust.

allStatesAreStates : Inside allStates States
allStatesAreStates v m = filter-prop isState (rows (atoms P)) v m

-- The seeds of the search: the valuations containing P.

withP : Subset Val
withP = ⟦ (λ v -> holdsIn v P) ⟧

-- Ust P: the successor closure of the states that contain P.  Every search
-- runs on it.  UstSearch is that one search, applied once.

private
  module UstSearch = ClosureOf withP allStates allStatesAreStates statesFinite

Ust : Subgraph
Ust = UstSearch.closure

ustInAllStates : ∀ⁱ[ v ∈ Ust ] v ∈ allStates
ustInAllStates {v} m = UstSearch.closureIn v m

-- Every member is a state, so the state condition can be read off it.

ustInStates : Inside Ust States
ustInStates v m = allStatesAreStates v (ustInAllStates m)

ustSeed : {v : Val} -> v ∈ allStates -> v ∈ˢ withP -> v ∈ Ust
ustSeed m e = UstSearch.closureSeed m e

-- Every member is reached, inside allStates, from a member of withP.

ustSeeded : ∀[ v ∈ Ust ] Seeded withP allStates v
ustSeeded = UstSearch.closureSeeded

ustClosed : Closed[ step ▷ allStates ] Ust
ustClosed mv mw st = UstSearch.closureClosed mv mw st

-- The seed and trail of ustSeeded lie in Ust: the seed by ustSeed, and the
-- trail because Ust is closed (reachesInto).

ustSeedTo : ∀[ w ∈ Ust ] Seeded withP Ust w
ustSeedTo w m =
  seededBy seed mu seedInSeeds (reachesInto ustClosed mu reaches)
  where
    open Seeded (ustSeeded w m)

    mu : seed ∈ Ust
    mu = ustSeed seedIn seedInSeeds
