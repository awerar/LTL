{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.1-Lib.Subsets -- sets with Boolean membership, kept apart from tests.
--
-- A test is a function A -> Bool, computed with at a point (filter, any,
-- ∧ᵇ, p x ≡ true).  A set, Subset A, wraps a test so that it cannot be
-- applied: one asks only whether x ∈ˢ E, and the two meet through the
-- constructor ⟦ p ⟧ (the set a test carves out) and the field test E (the
-- test that decides membership).  Since the record has eta, x ∈ˢ ⟦ p ⟧ is
-- p x ≡ true by computation, so the boundary costs no proof.
--
-- The algebra (∩, ∪) and the membership
-- lemmas below hold all the Boolean bookkeeping, so that proofs about sets
-- (LTL.1-Lib.Exhaustible, the graph layer) read as set reasoning.

module LTL.1-Lib.Subsets where

open import LTL.1-Lib.Prelude

record Subset (A : Set) : Set where
  constructor ⟦_⟧
  field
    test : A -> Bool

open Subset public

-- The implicit arguments the signatures below leave out.

private variable
  A B   : Set
  E F G : Subset A
  x     : A

------------------------------------------------------------------------
-- Membership, and quantifiers bounded by a set.  ∀[ x ∈ˢ E ] B  is
-- (x : _) -> x ∈ˢ E -> B; it has no implicit form, since x ∈ˢ E does not
-- determine x.

infix 4 _∈ˢ_ _∉ˢ_ _⊆ˢ_

_∈ˢ_ : A -> Subset A -> Set
x ∈ˢ E = test E x ≡ true

_∉ˢ_ : A -> Subset A -> Set
x ∉ˢ E = test E x ≡ false

infix 2 ∀ˢ-syntax

∀ˢ-syntax : Subset A -> (A -> Set) -> Set
∀ˢ-syntax E B = (x : _) -> x ∈ˢ E -> B x

syntax ∀ˢ-syntax E (λ x -> B) = ∀[ x ∈ˢ E ] B

_⊆ˢ_ : Subset A -> Subset A -> Set
E ⊆ˢ F = ∀[ x ∈ˢ E ] x ∈ˢ F

------------------------------------------------------------------------
-- The algebra

infixr 7 _∩_
infixr 6 _∪_

_∩_ : Subset A -> Subset A -> Subset A
E ∩ F = ⟦ (λ x -> test E x ∧ᵇ test F x) ⟧

_∪_ : Subset A -> Subset A -> Subset A
E ∪ F = ⟦ (λ x -> test E x ∨ᵇ test F x) ⟧

------------------------------------------------------------------------
-- Membership in an intersection and a union.  The sets are
-- explicit: Agda cannot read them back off the Boolean operators they unfold
-- to.

∈-∩⁺ : (E F : Subset A) -> x ∈ˢ E -> x ∈ˢ F -> x ∈ˢ E ∩ F
∈-∩⁺ {x = x} E F = ∧ᵇ-intro (test E x) (test F x)

∈-∩⁻ : (E F : Subset A) -> x ∈ˢ E ∩ F -> x ∈ˢ E × x ∈ˢ F
∈-∩⁻ {x = x} E F = ∧ᵇ-split (test E x) (test F x)

∈-∪⁻ : (E F : Subset A) -> x ∈ˢ E ∪ F -> x ∈ˢ E ⊎ x ∈ˢ F
∈-∪⁻ {x = x} E F = ∨ᵇ-true (test E x) (test F x)

------------------------------------------------------------------------
-- Inclusions

∩-fst : E ∩ F ⊆ˢ E
∩-fst {E = E} {F = F} x e = fst (∈-∩⁻ E F e)

∩-monoˡ : E ⊆ˢ F -> E ∩ G ⊆ˢ F ∩ G
∩-monoˡ {E = E} {F = F} {G = G} subset x e with ∈-∩⁻ E G e
... | inE , inG = ∈-∩⁺ F G (subset x inE) inG

∪-∩-distrib : (G H K : Subset A) -> (G ∪ H) ∩ K ⊆ˢ G ∩ K ∪ H ∩ K
∪-∩-distrib G H K x = ∧ᵇ∨ᵇ-distribʳ (test G x) (test H x) (test K x)

-- Distribution, forgetting K on the left
∪-∩-weaken : (G H K : Subset A) -> (G ∪ H) ∩ K ⊆ˢ G ∪ H ∩ K
∪-∩-weaken G H K x = ∧ᵇ∨ᵇ-weaken (test G x) (test H x) (test K x)
