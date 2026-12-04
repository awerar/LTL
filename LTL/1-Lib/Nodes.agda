{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.1-Lib.Nodes -- finite sets of nodes, for a node type with an equality
-- test eq (LTL.1-Lib.DecEq): the names of the hypotheses the graph searches
-- repeat, inductive finiteness (Finiteᵛ, listFinite), and the invariant of the
-- searches, Inside xs Pool.  That invariant is the bridge between the lists a
-- search walks and the set its pool is, and it gets the algebra (Inside-⊆,
-- Inside-∩, Inside-apart, Inside-∖) that LTL.1-Lib.Subsets gives ⊆ˢ.  Lists on
-- their own (∈ᵛ, ∖, ∩ˡ) are Membership's, in LTL.1-Lib.DecEq.
--
-- The graph layer (LTL.1-Lib.Graph, LTL.1-Lib.FairGraph) uses it at any node
-- type; LTL.5-States.Valuation instantiates it at Val, and that instance is
-- the one the rest of the development sees.  It re-exports Membership eq, so an
-- importer gets ≡ᵛ, ∈ᵛ, ≢ᵛ and their lemmas from the same application.
--
-- LTL.1-Lib.ListTests, LTL.1-Lib.Subsets and LTL.1-Lib.Exhaustible are
-- imported but not re-exported, so that two instances never bring two copies
-- of their names into scope.

open import LTL.1-Lib.Prelude
open import LTL.1-Lib.DecEq using (DecEq; module Membership; Finite)

module LTL.1-Lib.Nodes {Node : Set} (eq : DecEq Node) where

open import LTL.1-Lib.ListTests
open import LTL.1-Lib.Subsets
open import LTL.1-Lib.Exhaustible
open Membership eq public

------------------------------------------------------------------------
-- Names for the hypotheses the graph searches keep repeating.  Each is an
-- abbreviation, definitionally equal to the Pi-type it names.
--
--   Edges               a graph, given as its edge test
--   Subgraph            a vertex list, read as the subgraph it induces: the
--                       edges of the graph at hand between its members
--   Closed[ G ▷ ws ] C  C is closed under G-successors that lie in ws
--                       (▷ is Z's range restriction: G's edges into ws)
--   None f C            no member of C is in the set f (Inside's counterpart)
--   HoldsOutside R ws   R holds at every node outside ws -- the induction
--                       hypothesis of a removing search

Edges : Set
Edges = Node -> Node -> Bool

-- A synonym, so a list a search computes (reachable ws v, ws ∖ C) is a
-- subgraph as it stands.

Subgraph : Set
Subgraph = List Node

infix 4 Closed

Closed : (ws : Subgraph) (G : Edges) (C : List Node) -> Set
Closed ws G C = ∀ⁱ[ z ∈ C ] ∀ⁱ[ y ∈ ws ] (G z y ≡ true -> y ∈ C)

syntax Closed ws G C = Closed[ G ▷ ws ] C

None : Subset Node -> List Node -> Set
None f C = ∀[ z ∈ C ] z ∉ˢ f

HoldsOutside : (Node -> Set) -> Subgraph -> Set
HoldsOutside R ws = (z : Node) -> z ∈ᵛ ws ≡ false -> R z

------------------------------------------------------------------------
-- Inductive finiteness for nodes

-- Finiteᵛ Pool: Finite (LTL.1-Lib.DecEq) at eq, so a search that keeps
-- picking new nodes from Pool stops.  The superscript ᵛ marks the node
-- instance, as in ≡ᵛ and ∈ᵛ.

Finiteᵛ : Subset Node -> Set
Finiteᵛ Pool = Finite eq Pool

------------------------------------------------------------------------
-- The invariant the searches carry.  Inside xs Pool says every member of the
-- list xs is in the set Pool.  Taking x out of the candidates passes to
-- Pool ∩ ⟦ x ≢ᵛ_ ⟧ , exactly the smaller pool that next hands over, so the
-- candidates are the pool itself.  A removing search shrinks ws and keeps
-- Inside ws Pool; a growing one grows an accumulator acc and keeps
-- Inside (ws ∖ acc) Pool; a descending one moves a vertex r and keeps
-- Inside (reachable ws r) Pool.

-- Naming convention for the searches built on this (in LTL.1-Lib.Graph,
-- grow, the growing search behind closure; in LTL.1-Lib.FairGraph, the
-- removing fairOrCert and the descending descend):
--   subset  an inclusion: Inside xs Pool, xs ⊆ ys, or E ⊆ˢ F;
--   fin     the Finiteᵛ Pool the search recurses on;
--   avail   the "available" invariant of a growing or descending search,
--           Inside (ws ∖ acc) Pool: every candidate in ws not yet in the
--           accumulator acc is still in the pool, or
--           Inside (reachable ws r) Pool: everything r reaches is;
--   next    the field of everyPick: next x x∈ proves the pool left
--           after picking x finite, where x∈ says x is in the pool.
-- A search is one recursive function, named for what it does or returns: it
-- matches fin as everyPick next and cases on decideAll with a with-clause.
-- allTrue stops, counterexample x recurses on the smaller pool that next
-- hands over.  grow runs decideAny instead: noneTrue stops, witness x
-- recurses.  Each search
-- returns its correctness with its answer, so no lemma is proved about it.

Inside : List Node -> Subset Node -> Set
Inside xs Pool = ∀[ x ∈ xs ] x ∈ˢ Pool

-- Its algebra: Inside xs E composes with ⊆ on the left and with ∩ on the
-- right, so the invariants of the searches are proved by set reasoning
-- rather than Boolean case analysis.

Inside-⊆ : {xs ys : List Node} {E : Subset Node}
        -> xs ⊆ ys -> Inside ys E -> Inside xs E
Inside-⊆ s h z m = h z (s z m)

Inside-∩ : {xs : List Node} {E F : Subset Node}
        -> Inside xs E -> Inside xs F -> Inside xs (E ∩ F)
Inside-∩ {E = E} {F} h k z m = ∈-∩⁺ E F (h z m) (k z m)

-- A list inside a set that x is not in holds no x.
Inside-apart : {xs : List Node} {x : Node} (E : Subset Node) -> x ∉ˢ E
            -> Inside xs E -> Inside xs ⟦ x ≢ᵛ_ ⟧
Inside-apart E q h z m = separate E q (h z m)

-- Taking C, with x in it, out of the list takes x out of the pool: if what
-- is left lies inside a list xs in Pool, it lies in the smaller pool that
-- next hands over.  A removing search has xs = ws (∖-⊆), a growing one the
-- candidates of the round before (∖-antitone).

Inside-∖ : {Pool : Subset Node} {xs : List Node} (ws : Subgraph) (C : List Node)
        -> {x : Node} -> ws ∖ C ⊆ xs -> Inside xs Pool -> x ∈ C
        -> Inside (ws ∖ C) (Pool ∩ ⟦ x ≢ᵛ_ ⟧)
Inside-∖ ws C {x} s subset m =
  Inside-∩ (Inside-⊆ s subset)
           (Inside-apart ⟦ (λ z -> ¬ᵇ (z ∈ᵛ C)) ⟧ (cong ¬ᵇ_ (∈ᵛ-complete C x m))
                         (filter-prop _ ws))

------------------------------------------------------------------------
-- A list in hand is a finite pool.  A one-point pool is exhausted after one
-- pick, since nothing in it differs from that point; and listSet (x ∷ xs) is
-- singleton x ∪ listSet xs by computation, so exhaustibleUnion adds the
-- points one at a time.  No search counts anything.

singletonFinite : (x : Node) -> Finiteᵛ (singleton x)
singletonFinite x =
  everyPick (λ y y∈ -> everyPick (λ z z∈ -> emptyElim (sameAgain y z y∈ z∈)))
  where
    -- y and z are both x, so z is no pick apart from y
    sameAgain : (y z : Node) -> y ≡ᵛ x ≡ true -> (z ≡ᵛ x) ∧ᵇ (y ≢ᵛ z) ≡ true
             -> Empty
    sameAgain y z ey ez =
      true≢false
        (trans (sym (∧ᵇ-trueʳ (z ≡ᵛ x) (y ≢ᵛ z) ez))
               (subst (λ u -> y ≢ᵛ u ≡ false)
                      (trans (≡ᵛ-sound y x ey)
                             (sym (≡ᵛ-sound z x (∧ᵇ-trueˡ (z ≡ᵛ x) (y ≢ᵛ z) ez))))
                      (≢ᵛ-self y)))

listFinite : (xs : List Node) -> Finiteᵛ (listSet xs)
listFinite []       = everyPick (λ x ())
listFinite (x ∷ xs) = exhaustibleUnion (singletonFinite x) (listFinite xs)
