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
-- The algebra (∩, ∪, preimage ⁻¹, product ×ˢ, everything) and the membership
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

infixr 7 _∩_ _×ˢ_
infixr 6 _∪_
infix  8 _⁻¹_

everything : Subset A
everything = ⟦ (λ _ -> true) ⟧

_∩_ : Subset A -> Subset A -> Subset A
E ∩ F = ⟦ (λ x -> test E x ∧ᵇ test F x) ⟧

_∪_ : Subset A -> Subset A -> Subset A
E ∪ F = ⟦ (λ x -> test E x ∨ᵇ test F x) ⟧

-- The preimage of E under f.
_⁻¹_ : (B -> A) -> Subset A -> Subset B
f ⁻¹ E = ⟦ (λ y -> test E (f y)) ⟧

_×ˢ_ : Subset A -> Subset B -> Subset (A × B)
E ×ˢ F = ⟦ (λ p -> test E (fst p) ∧ᵇ test F (snd p)) ⟧

------------------------------------------------------------------------
-- Membership in an intersection, a union and a product.  The sets are
-- explicit: Agda cannot read them back off the Boolean operators they unfold
-- to.

∈-∩⁺ : (E F : Subset A) -> x ∈ˢ E -> x ∈ˢ F -> x ∈ˢ E ∩ F
∈-∩⁺ {x = x} E F = ∧ᵇ-intro (test E x) (test F x)

∈-∩⁻ : (E F : Subset A) -> x ∈ˢ E ∩ F -> x ∈ˢ E × x ∈ˢ F
∈-∩⁻ {x = x} E F = ∧ᵇ-split (test E x) (test F x)

∈-∪⁻ : (E F : Subset A) -> x ∈ˢ E ∪ F -> x ∈ˢ E ⊎ x ∈ˢ F
∈-∪⁻ {x = x} E F = ∨ᵇ-true (test E x) (test F x)

∈-×ˢ⁻ : (E : Subset A) (F : Subset B) {x : A} {y : B}
     -> (x , y) ∈ˢ E ×ˢ F -> x ∈ˢ E × y ∈ˢ F
∈-×ˢ⁻ E F {x} {y} = ∧ᵇ-split (test E x) (test F y)

------------------------------------------------------------------------
-- Inclusions

⊆ˢ-refl : E ⊆ˢ E
⊆ˢ-refl x e = e

⊆ˢ-trans : E ⊆ˢ F -> F ⊆ˢ G -> E ⊆ˢ G
⊆ˢ-trans s t x e = t x (s x e)

∩-intro : E ⊆ˢ F -> E ⊆ˢ G -> E ⊆ˢ F ∩ G
∩-intro {F = F} {G = G} s t x e = ∈-∩⁺ F G (s x e) (t x e)

∩-fst : E ∩ F ⊆ˢ E
∩-fst {E = E} {F = F} x e = fst (∈-∩⁻ E F e)

∩-snd : E ∩ F ⊆ˢ F
∩-snd {E = E} {F = F} x e = snd (∈-∩⁻ E F e)

∩-monoˡ : E ⊆ˢ F -> E ∩ G ⊆ˢ F ∩ G
∩-monoˡ {E = E} {F = F} {G = G} subset x e with ∈-∩⁻ E G e
... | inE , inG = ∈-∩⁺ F G (subset x inE) inG

∪-∩-distrib : (G H K : Subset A) -> (G ∪ H) ∩ K ⊆ˢ G ∩ K ∪ H ∩ K
∪-∩-distrib G H K x = ∧ᵇ∨ᵇ-distribʳ (test G x) (test H x) (test K x)

-- Distribution, forgetting K on the left
∪-∩-weaken : (G H K : Subset A) -> (G ∪ H) ∩ K ⊆ˢ G ∪ H ∩ K
∪-∩-weaken G H K x = ∧ᵇ∨ᵇ-weaken (test G x) (test H x) (test K x)

-- A pair in E ×ˢ F that lies outside G in its first component or outside H
-- in its second is in (E ∩ G) ×ˢ F or in E ×ˢ (F ∩ H).

×ˢ-split : (E : Subset A) (F : Subset B) (G : Subset A) (H : Subset B)
        -> (E ×ˢ F) ∩ (fst ⁻¹ G ∪ snd ⁻¹ H) ⊆ˢ (E ∩ G) ×ˢ F ∪ E ×ˢ (F ∩ H)
×ˢ-split E F G H (u , v) =
  split (test E u) (test F v) (test G u) (test H v)
  where
    split : (e f r s : Bool)
         -> (e ∧ᵇ f) ∧ᵇ (r ∨ᵇ s) ≡ true
         -> (e ∧ᵇ r) ∧ᵇ f ∨ᵇ e ∧ᵇ f ∧ᵇ s ≡ true
    split true  true  true  s h = refl
    split true  true  false s h = h
    split true  false r     s ()
    split false f     r     s ()
