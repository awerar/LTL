{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.1-Lib.Base -- Nat, Bool, Empty, Unit and propositional equality, with
-- shareEq, which names a value once so that the evaluator computes it once.
--
-- No standard library: Nat, Bool and ≡ are Agda's builtins.  They have to be,
-- since Agda.Builtin.String (used by LTL.9-Display.Pretty) binds the
-- NATURAL and EQUALITY builtins to them, and LTL.Statement uses the same
-- Bool.  Empty and Unit are LTL.Statement's own, the meanings of the formulas
-- ⊥ and ⊤, so the semantics of ¬ is literally a function into Empty.  They keep these names because ⊥
-- and ⊤ are the formulas.

module LTL.1-Lib.Base where

------------------------------------------------------------------------
-- Natural numbers

open import Agda.Builtin.Nat public using (Nat; zero; suc; _+_)
  renaming (_-_ to _∸_)

------------------------------------------------------------------------
-- Bool

open import Agda.Builtin.Bool public using (Bool; true; false)

-- The implicit arguments the signatures below leave out.

private variable
  A B C : Set
  x y z : A

infix 0 if_then_else_

if_then_else_ : Bool -> A -> A -> A
if true  then x else _ = x
if false then _ else y = y

------------------------------------------------------------------------
-- Empty and Unit

open import LTL.Statement public using (Empty; Unit; tt)

emptyElim : Empty -> A
emptyElim ()

------------------------------------------------------------------------
-- Propositional equality

open import Agda.Builtin.Equality public using (_≡_; refl)

sym : x ≡ y -> y ≡ x
sym refl = refl

trans : x ≡ y -> y ≡ z -> x ≡ z
trans refl q = q

cong : (f : A -> B) {x y : A} -> x ≡ y -> f x ≡ f y
cong f refl = refl

cong₂ : (f : A -> B -> C) {x x' : A} {y y' : B}
      -> x ≡ x' -> y ≡ y' -> f x y ≡ f x' y'
cong₂ f refl refl = refl

subst : (P : A -> Set) {x y : A} -> x ≡ y -> P x -> P y
subst P refl px = px

-- x bound once, with its equation: f's body names x by a variable, so
-- however often its terms mention it, x is computed once.  Agda's
-- evaluator shares a function's arguments, not repeated subterms.
shareEq : (P : A -> Set) (x : A) -> ((y : A) -> x ≡ y -> P y) -> P x
shareEq P x f = f x refl
