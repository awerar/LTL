{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Closure -- Ust P, the set of states the searches explore.
--
-- allStates is what the derivations quantify over: ⊢ beta allStates is
-- state completeness.  The searches are computed, so they run on a smaller
-- set Ust with three properties:
--
--   ustInAllStates      every member is a state;
--   ustSeed    every state containing P is a member;
--   ustClosed  the successors of a member are members.
--
-- ustClosed lets a refutation of u use all state-successors of u; ustSeed lets
-- a state outside Ust be disposed of without the search, since it cannot
-- contain P.
--
-- Ust is the successor closure of the states containing P, by the growing
-- search of LTL.1-Lib.Graph over allStates.  That search GROWS its
-- accumulator, so it recurses on a Finiteᵛ proof rather than a length: the
-- states are a finite set (statesFinite), and allStates lies in it.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.Closure (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.RowFinite using (guardedRowFinite)
open import LTL.5-States.State P
open import LTL.5-States.Step P

-- The growing search, at the edge test step.  LTL.6-Countermodel.Walk makes
-- the application the other P-modules see; this one stays private.
open import LTL.1-Lib.Graph valEq step
  using (closure; closureIn; closureSeed; closureClosed)

------------------------------------------------------------------------
-- The pool of the search: the states.  Each round picks a new one, and
-- statesFinite says that cannot go on forever; every set of rows is finite
-- (LTL.5-States.RowFinite), so this is the guarded proof at States.

statesFinite : Finiteᵛ States
statesFinite = guardedRowFinite (atoms P) States

-- Named rather than applied inline: giving filter-prop its list argument
-- against the folded  allStates  keeps the elaborator from unfolding Ust.

allStatesAreStates : Inside allStates States
allStatesAreStates v m = filter-prop isState (rows (atoms P)) v m

-- The seeds of the search: the valuations containing P.

withP : Subset Val
withP = ⟦ (λ v -> holdsIn v P) ⟧

-- Ust P: the successor closure of the states that contain P.  Every search
-- runs on it.

Ust : Subgraph
Ust = closure withP allStates allStatesAreStates statesFinite

ustInAllStates : ∀ⁱ[ v ∈ Ust ] v ∈ allStates
ustInAllStates {v} m = closureIn withP allStates allStatesAreStates statesFinite v m

-- Every member is a state, so (S2) can be read off it.

ustInStates : Inside Ust States
ustInStates v m = allStatesAreStates v (ustInAllStates m)

ustSeed : {v : Val} -> v ∈ allStates -> v ∈ˢ withP -> v ∈ Ust
ustSeed m e = closureSeed withP allStates allStatesAreStates statesFinite m e

ustClosed : Closed[ step ▷ allStates ] Ust
ustClosed mv mw st =
  closureClosed withP allStates allStatesAreStates statesFinite mv mw st
