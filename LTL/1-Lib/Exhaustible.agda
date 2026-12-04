{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.1-Lib.Exhaustible -- pools that picking exhausts: inductively finite
-- sets, after the bar inductive type of Coquand and Siles, "A Decision
-- Procedure for Regular Expression Equivalence in Type Theory" (CPP 2011).
--
--   Exhaustible Apart Pool   holds when, starting from Pool and repeatedly
--                            picking an x in Pool and passing to
--                            Pool ∩ Apart x , one always stops.
--
-- Apart x is the set of what may still be picked after x.  In every use it
-- is "differs from x" (≢ᵛ, LTL.1-Lib.DecEq's Finite), so
-- Pool ∩ Apart x is Pool without x, and exhaustibility says one cannot pick
-- distinct elements of Pool forever.  Every search in the development
-- recurses on an Exhaustible proof, including closure (LTL.1-Lib.Graph),
-- whose accumulator grows and so has no decreasing measure.  The
-- constructor everyPick answers every possible pick: its one field next says
-- that for every x in the pool (x∈), the pool left after picking x is
-- exhaustible.  An empty pool is
-- everyPick of an absurd function.  It is an inductive record with pattern
-- matching, so proofs match on everyPick next and recurse on next x x∈.
--
-- Pools and apartness are sets (LTL.1-Lib.Subsets), which keeps Exhaustible
-- in Set; the proofs below are set reasoning over that module's algebra.
-- Finite (LTL.1-Lib.DecEq) is Exhaustible with inequality as the apartness;
-- the finite pools themselves come from listFinite (LTL.1-Lib.Nodes): every
-- search runs over a list in hand.  Subsets and unions of exhaustible pools
-- are exhaustible, which is all listFinite needs.

module LTL.1-Lib.Exhaustible where

open import LTL.1-Lib.Prelude
open import LTL.1-Lib.Subsets

-- An apartness gives, for each x, the set of what may be picked after x.

Apartness : Set -> Set
Apartness A = A -> Subset A

-- The implicit arguments the signatures below leave out.

private variable
  A B        : Set
  Pool Pool' : Subset A
  Apart      : Apartness A

------------------------------------------------------------------------
-- Exhaustible, and a subset of an exhaustible pool is exhaustible

record Exhaustible {A : Set} (Apart : Apartness A) (Pool : Subset A)
                   : Set where
  inductive
  pattern
  constructor everyPick
  field
    next : ∀[ x ∈ˢ Pool ] Exhaustible Apart (Pool ∩ Apart x)

exhaustibleSubset : Pool ⊆ˢ Pool'
                 -> Exhaustible Apart Pool' -> Exhaustible Apart Pool
exhaustibleSubset subset (everyPick next) =
  everyPick (λ x x∈ ->
    exhaustibleSubset (∩-monoˡ subset) (next x (subset x x∈)))

------------------------------------------------------------------------
-- Union, by lexicographic induction: on Pool₁'s proof when the picked x is
-- in Pool₁, and on Pool₂'s, with Pool₁'s unchanged, when x is in Pool₂.
-- exhaustibleSubset replaces funext, since the two sides are only pointwise
-- equal sets.

exhaustibleUnion : {A : Set} {Apart : Apartness A} {Pool₁ Pool₂ : Subset A}
                -> Exhaustible Apart Pool₁ -> Exhaustible Apart Pool₂
                -> Exhaustible Apart (Pool₁ ∪ Pool₂)
exhaustibleUnion {A} {Apart} {Pool₁} (everyPick next₁) ex₂ = inner ex₂
  where
    inner : {Pool₂ : Subset A}
         -> Exhaustible Apart Pool₂ -> Exhaustible Apart (Pool₁ ∪ Pool₂)
    inner {Pool₂} ex₂@(everyPick next₂) = everyPick pick
      where
        pick : ∀[ x ∈ˢ Pool₁ ∪ Pool₂ ]
                 Exhaustible Apart ((Pool₁ ∪ Pool₂) ∩ Apart x)
        pick x x∈ = [ from₁ , from₂ ] (∈-∪⁻ Pool₁ Pool₂ x∈)
          where
            from₁ : x ∈ˢ Pool₁
                 -> Exhaustible Apart ((Pool₁ ∪ Pool₂) ∩ Apart x)
            from₁ x∈₁ =
              exhaustibleSubset (∪-∩-distrib Pool₁ Pool₂ (Apart x))
                (exhaustibleUnion (next₁ x x∈₁) (exhaustibleSubset ∩-fst ex₂))

            from₂ : x ∈ˢ Pool₂
                 -> Exhaustible Apart ((Pool₁ ∪ Pool₂) ∩ Apart x)
            from₂ x∈₂ =
              exhaustibleSubset (∪-∩-weaken Pool₁ Pool₂ (Apart x))
                (inner (next₂ x x∈₂))
