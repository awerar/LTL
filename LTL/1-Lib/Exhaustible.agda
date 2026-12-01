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
-- is "differs from x" (≢ᵛ, ≢ᵇ, or prodApart: differs in some component), so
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
-- the finite pools themselves are boolFinite (LTL.1-Lib.DecEq), listFinite
-- (LTL.1-Lib.Nodes, from a list in hand) and guardedRowFinite
-- (LTL.5-States.RowFinite, the rows over a list of atoms).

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

------------------------------------------------------------------------
-- Product: the load-bearing closure lemma, by the same lexicographic
-- induction as union.  Picking (x , y) leaves the pairs that differ from it
-- in the first component or in the second (×ˢ-split).

prodApart : Apartness A -> Apartness B -> Apartness (A × B)
prodApart Apart₁ Apart₂ (x , y) = fst ⁻¹ Apart₁ x ∪ snd ⁻¹ Apart₂ y

exhaustibleProd : {A B : Set} {Apart₁ : Apartness A} {Apart₂ : Apartness B}
               -> {Pool₁ : Subset A} {Pool₂ : Subset B}
               -> Exhaustible Apart₁ Pool₁ -> Exhaustible Apart₂ Pool₂
               -> Exhaustible (prodApart Apart₁ Apart₂) (Pool₁ ×ˢ Pool₂)
exhaustibleProd {A} {B} {Apart₁} {Apart₂} {Pool₁} (everyPick next₁) ex₂ =
  inner ex₂
  where
    inner : {Pool₂ : Subset B} -> Exhaustible Apart₂ Pool₂
         -> Exhaustible (prodApart Apart₁ Apart₂) (Pool₁ ×ˢ Pool₂)
    inner {Pool₂} ex₂@(everyPick next₂) = everyPick pick
      where
        pick : ∀[ p ∈ˢ Pool₁ ×ˢ Pool₂ ]
                 Exhaustible (prodApart Apart₁ Apart₂)
                             ((Pool₁ ×ˢ Pool₂) ∩ prodApart Apart₁ Apart₂ p)
        pick (x , y) xy∈ with ∈-×ˢ⁻ Pool₁ Pool₂ xy∈
        ... | x∈ , y∈ =
          exhaustibleSubset (×ˢ-split Pool₁ Pool₂ (Apart₁ x) (Apart₂ y))
            (exhaustibleUnion (exhaustibleProd (next₁ x x∈) ex₂)
                              (inner (next₂ y y∈)))

------------------------------------------------------------------------
-- The preimage along a map f that, on a domain Dom, keeps apart what is
-- apart: Apart₂-related members of Dom go to Apart₁-related elements.

exhaustiblePreimage : {A B : Set} {Apart₁ : Apartness A} {Apart₂ : Apartness B}
                   -> (f : B -> A) (Dom : Subset B)
                   -> (∀[ y ∈ˢ Dom ] ∀[ z ∈ˢ Dom ]
                         (z ∈ˢ Apart₂ y -> f z ∈ˢ Apart₁ (f y)))
                   -> {Pool : Subset A} -> Exhaustible Apart₁ Pool
                   -> Exhaustible Apart₂ (Dom ∩ f ⁻¹ Pool)
exhaustiblePreimage {A} {B} {Apart₁} {Apart₂} f Dom keepsApart {Pool}
                    (everyPick next) = everyPick pick
  where
    pick : ∀[ y ∈ˢ Dom ∩ f ⁻¹ Pool ]
             Exhaustible Apart₂ ((Dom ∩ f ⁻¹ Pool) ∩ Apart₂ y)
    pick y y∈ with ∈-∩⁻ Dom (f ⁻¹ Pool) y∈
    ... | yDom , fy∈ =
      exhaustibleSubset keep
        (exhaustiblePreimage f Dom keepsApart (next (f y) fy∈))
      where
        keep : (Dom ∩ f ⁻¹ Pool) ∩ Apart₂ y ⊆ˢ Dom ∩ f ⁻¹ (Pool ∩ Apart₁ (f y))
        keep z z∈ with ∈-∩⁻ (Dom ∩ f ⁻¹ Pool) (Apart₂ y) z∈
        ... | inBoth , apart with ∈-∩⁻ Dom (f ⁻¹ Pool) inBoth
        ...   | inDom , fz∈ =
          ∈-∩⁺ Dom (f ⁻¹ (Pool ∩ Apart₁ (f y))) inDom
               (∈-∩⁺ {x = f z} Pool (Apart₁ (f y)) fz∈
                     (keepsApart y yDom z inDom apart))
