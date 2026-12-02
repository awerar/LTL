{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.3-Rules.Prop -- the propositional rules the procedure uses: (L1)
-- transitivity, (L7) ¬ A ⇒ A ⇒ B, double negation, conjunction, and the
-- rules that close a refutation.
--
-- Each rule is one pc node at a scheme (pcScheme, LTL.2-Syntax.Deriv),
-- closed by modus ponens against its premises: the scheme is a small
-- formula over the variables a, b, c, d, checked by refl, and Agda reads
-- the instance off the premises.  So a rule costs its premises and a
-- constant, which is what keeps the generated derivations short.  liftP
-- alone is (P1) itself.

module LTL.3-Rules.Prop where

open import LTL.2-Syntax.Deriv public

-- The formulas the signatures below leave implicit.

private variable
  A B C D : Formula

-- The variables of the schemes.

private
  a b c d : Formula
  a = var 0
  b = var 1
  c = var 2
  d = var 3

------------------------------------------------------------------------
-- Under an antecedent

-- A theorem holds under any antecedent: (P1) and modus ponens.
liftP : ⊢ A -> ⊢ C ⇒ A
liftP e = mp p1 e

-- (L1)
⇒Trans : ⊢ A ⇒ B -> ⊢ B ⇒ C -> ⊢ A ⇒ C
⇒Trans f g =
  mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ []) ((a ⇒ b) ⇒ (b ⇒ c) ⇒ a ⇒ c) refl) f) g

-- Two consequences of C, combined by a two-premise implication.
combine : ⊢ C ⇒ A -> ⊢ C ⇒ B -> ⊢ A ⇒ B ⇒ D -> ⊢ C ⇒ D
combine f g h =
  mp (mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ [])
                       ((c ⇒ a) ⇒ (c ⇒ b) ⇒ (a ⇒ b ⇒ d) ⇒ c ⇒ d) refl) f) g) h

------------------------------------------------------------------------
-- Negation

-- (L7) first half; p1 is the second.  It turns a refutation ⊢ ¬ chi w into
-- ⊢ chi w ⇒ C.
¬Elim : ⊢ ¬ A ⇒ A ⇒ B
¬Elim = pcScheme (_ ∷ _ ∷ []) (¬ a ⇒ a ⇒ b) refl

dne : ⊢ ¬ ¬ A ⇒ A
dne = pcScheme (_ ∷ []) (¬ ¬ a ⇒ a) refl

-- A formula that implies both B and ¬ B is refuted.
refute : ⊢ C ⇒ B -> ⊢ C ⇒ ¬ B -> ⊢ ¬ C
refute f g =
  mp (mp (pcScheme (_ ∷ _ ∷ []) ((a ⇒ b) ⇒ (a ⇒ ¬ b) ⇒ ¬ a) refl) f) g

-- A formula that implies its own negation is refuted.
¬Intro : ⊢ A ⇒ ¬ A -> ⊢ ¬ A
¬Intro f = mp (pcScheme (_ ∷ []) ((a ⇒ ¬ a) ⇒ ¬ a) refl) f

-- A refutation passes back along an implication.
modusTollens : ⊢ A ⇒ B -> ⊢ ¬ B -> ⊢ ¬ A
modusTollens f g =
  mp (mp (pcScheme (_ ∷ _ ∷ []) ((a ⇒ b) ⇒ ¬ b ⇒ ¬ a) refl) f) g

------------------------------------------------------------------------
-- Conjunction.  A ∧ B is ¬ (A ⇒ ¬ B).

∧Fst : ⊢ A ∧ B ⇒ A
∧Fst = pcScheme (_ ∷ _ ∷ []) (a ∧ b ⇒ a) refl

∧Snd : ⊢ A ∧ B ⇒ B
∧Snd = pcScheme (_ ∷ _ ∷ []) (a ∧ b ⇒ b) refl

∧Intro : ⊢ A ⇒ B ⇒ A ∧ B
∧Intro = pcScheme (_ ∷ _ ∷ []) (a ⇒ b ⇒ a ∧ b) refl
