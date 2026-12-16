{-# OPTIONS --safe --without-K --exact-split #-}

-- This file contains the proof statement, and may only be modified by hand

module LTL.Statement where
  open import Agda.Builtin.Equality
  open import Agda.Builtin.Bool
  open import Agda.Builtin.List
  open import Agda.Builtin.Nat

  Var : Set
  Var = Nat

  data Empty : Set where

  record Unit : Set where
    constructor tt

  record _↔_ (A B : Set) : Set where
    constructor iff
    field to : A -> B ; from : B -> A

  data _⊎_ (A B : Set) : Set where
    inl : A -> A ⊎ B
    inr : B -> A ⊎ B

  data Σ (A : Set) (B : A -> Set) : Set where
    _,_ : (x : A) -> B x -> Σ A B

  _×_ : Set -> Set -> Set
  A × B = Σ A (λ _ -> B)

  data Formula : Set where
    var : Var -> Formula
    ⊤   : Formula
    ⊥   : Formula
    ¬_  : Formula -> Formula
    _⇒_ : Formula -> Formula -> Formula
    _⇔_ : Formula -> Formula -> Formula
    _∧_ : Formula -> Formula -> Formula
    _∨_ : Formula -> Formula -> Formula
    ○_  : Formula -> Formula
    □_  : Formula -> Formula
    _U_ : Formula -> Formula -> Formula

  infix  30 ¬_ ○_ □_
  infixr 25 _U_
  infixr 22 _∧_
  infixr 21 _∨_
  infixr 20 _⇒_
  infix  19 _⇔_
  infix  10 ⊢_
  infix   3 _↔_
  infixr 4 _,_
  infixr 2 _×_
  infixr 1 _⊎_

  not : Bool -> Bool
  not true  = false
  not false = true

  imp : Bool -> Bool -> Bool
  imp true  b = b
  imp false b = true

  and : Bool -> Bool -> Bool
  and true  b = b
  and false b = false

  or : Bool -> Bool -> Bool
  or true  b = true
  or false b = b

  eq : Bool -> Bool -> Bool
  eq a b = and (imp a b) (imp b a)

  evalSkel : (Formula -> Bool) -> Formula -> Bool
  evalSkel ρ ⊤       = true
  evalSkel ρ ⊥       = false
  evalSkel ρ (¬ A)   = not (evalSkel ρ A)
  evalSkel ρ (A ⇒ B) = imp (evalSkel ρ A) (evalSkel ρ B)
  evalSkel ρ (A ⇔ B) = eq (evalSkel ρ A) (evalSkel ρ B)
  evalSkel ρ (A ∧ B) = and (evalSkel ρ A) (evalSkel ρ B)
  evalSkel ρ (A ∨ B) = or (evalSkel ρ A) (evalSkel ρ B)
  evalSkel ρ (var x) = ρ (var x)
  evalSkel ρ (○ A)   = ρ (○ A)
  evalSkel ρ (□ A)   = ρ (□ A)
  evalSkel ρ (A U B) = ρ (A U B)

  Tautology : Formula -> Set
  Tautology A = (ρ : Formula -> Bool) -> evalSkel ρ A ≡ true

  data ⊢_ : Formula -> Set where
    k□ : {A B : Formula} -> ⊢ □ (A ⇒ B) ⇒ □ A ⇒ □ B
    k○ : {A B : Formula} -> ⊢ ○ (A ⇒ B) ⇒ ○ A ⇒ ○ B
    exp : {A : Formula} -> ⊢ □ A ⇒ A ∧ ○ A ∧ ○ □ A
    ind : {A : Formula} -> ⊢ □ (A ⇒ ○ A) ⇒ A ⇒ □ A
    lin : {A : Formula} -> ⊢ ○ ¬ A ⇔ ¬ ○ A
    uexp : {A B : Formula} -> ⊢ A U B ⇔ B ∨ (A ∧ ○ (A U B))
    uev  : {A B : Formula} -> ⊢ A U B ⇒ ¬ □ ¬ B

    mp : {A B : Formula} -> ⊢ A ⇒ B -> ⊢ A -> ⊢ B
    gen : {A : Formula} -> ⊢ A -> ⊢ □ A

    pc : {A : Formula} -> Tautology A -> ⊢ A

  Instant : Set
  Instant = Var -> Bool

  Interpretation : Set
  Interpretation = Nat -> Instant

  Period : Set
  Period = List Instant

  record Position : Set where
    constructor at
    field
      now  : Instant
      rest : Period
  open Position

  record Lasso : Set where
    field
      start : Period
      loop  : Position
  open Lasso

  initial : Lasso -> Position
  initial l with start l
  ... | []     = loop l
  ... | x ∷ xs = at x xs

  step : Lasso -> Position -> Position
  step l (at _ (y ∷ ys)) = at y ys
  step l (at _ [])       = loop l

  position : Lasso -> Nat -> Position
  position l zero    = initial l
  position l (suc n) = step l (position l n)

  interpret : Lasso -> Interpretation
  interpret l n = now (position l n)

  infix   4 _,_⊨_

  _,_⊨_ : Interpretation -> Nat -> Formula -> Set
  σ , n ⊨ var x = σ n x ≡ true
  σ , n ⊨ ⊤     = Unit
  σ , n ⊨ ⊥     = Empty
  σ , n ⊨ ¬ A   = σ , n ⊨ A -> Empty
  σ , n ⊨ A ⇒ B = σ , n ⊨ A -> σ , n ⊨ B
  σ , n ⊨ A ⇔ B = (σ , n ⊨ A) ↔ (σ , n ⊨ B)
  σ , n ⊨ A ∧ B = (σ , n ⊨ A) × (σ , n ⊨ B)
  σ , n ⊨ A ∨ B = (σ , n ⊨ A) ⊎ (σ , n ⊨ B)
  σ , n ⊨ ○ A   = σ , suc n ⊨ A
  σ , n ⊨ □ A   = (k : Nat) -> σ , k + n ⊨ A
  σ , n ⊨ A U B = Σ Nat (λ k -> (σ , k + n ⊨ B) × ((j : Nat) -> (j < k) ≡ true -> σ , j + n ⊨ A))

  Valid : Formula -> Set
  Valid f = (lasso : Lasso) -> (interpret lasso) , 0 ⊨ f

  record LassoCountermodel (f : Formula) : Set where
    constructor counter
    field
      lasso : Lasso
      falseAtStart : (interpret lasso) , 0 ⊨ (¬ f)

  record DecisionProcedure : Set where
    field
      decideValid : Formula -> Bool
      validIfTrue : (f : Formula) -> decideValid f ≡ true -> Valid f
      counterIfFalse : (f : Formula) -> decideValid f ≡ false -> LassoCountermodel f

  record Statement : Set where
    field
      procedure      : DecisionProcedure
      deriveComplete : (f : Formula) -> (⊢ f) ↔ Valid f
      countermodelComplete  : (f : Formula) -> LassoCountermodel f ↔ (Valid f -> Empty)