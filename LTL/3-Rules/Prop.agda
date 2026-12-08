{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.3-Rules.Prop -- the propositional rules the procedure uses: (L1)
-- transitivity, (L7) ¬ A ⇒ A ⇒ B, double negation, conjunction, and the
-- rules that close a refutation.
--
-- Each rule is one pc node at a scheme (pcScheme, LTL.2-Syntax.Deriv),
-- closed by modus ponens against its premises: the scheme is a small
-- formula over the variables a, b, c, d, checked by refl, and Agda reads
-- the instance off the premises.  So a rule costs its premises and a
-- constant, which is what keeps the generated derivations short.

module LTL.3-Rules.Prop where

open import LTL.2-Syntax.Deriv public
open import LTL.2-Syntax.SkelLemmas using (⇒List)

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

-- A theorem holds under any antecedent.
liftP : ⊢ A -> ⊢ C ⇒ A
liftP e = mp (pcScheme (_ ∷ _ ∷ []) (a ⇒ b ⇒ a) refl) e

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

-- (L7) first half; liftP is the second.  It turns a refutation ⊢ ¬ chi w into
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

¬⊥ : ⊢ ¬ ⊥
¬⊥ = pcScheme [] (¬ ⊥) refl

-- Refutations under a hypothesis D.  A formula that, under D, implies a
-- refuted one is refuted under D.
refuteUnder : ⊢ D ⇒ A ⇒ B -> ⊢ ¬ B -> ⊢ D ⇒ ¬ A
refuteUnder f g =
  mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ []) ((c ⇒ a ⇒ b) ⇒ ¬ b ⇒ c ⇒ ¬ a) refl) f) g

-- A formula that, under D, implies B, where B implies C and the formula
-- implies ¬ C, is refuted under D.
contradictUnder : ⊢ D ⇒ A ⇒ B -> ⊢ B ⇒ C -> ⊢ A ⇒ ¬ C -> ⊢ D ⇒ ¬ A
contradictUnder f g h =
  mp (mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ [])
                       ((d ⇒ a ⇒ b) ⇒ (b ⇒ c) ⇒ (a ⇒ ¬ c) ⇒ d ⇒ ¬ a) refl) f) g) h

-- A refutation passes back along an implication.
modusTollens : ⊢ A ⇒ B -> ⊢ ¬ B -> ⊢ ¬ A
modusTollens f g =
  mp (mp (pcScheme (_ ∷ _ ∷ []) ((a ⇒ b) ⇒ ¬ b ⇒ ¬ a) refl) f) g

------------------------------------------------------------------------
-- Conjunction

∧Fst : ⊢ A ∧ B ⇒ A
∧Fst = pcScheme (_ ∷ _ ∷ []) (a ∧ b ⇒ a) refl

∧Snd : ⊢ A ∧ B ⇒ B
∧Snd = pcScheme (_ ∷ _ ∷ []) (a ∧ b ⇒ b) refl

∧Intro : ⊢ A ⇒ B ⇒ A ∧ B
∧Intro = pcScheme (_ ∷ _ ∷ []) (a ⇒ b ⇒ a ∧ b) refl

------------------------------------------------------------------------
-- A chain  A1 ⇒ ... ⇒ An ⇒ C  with every Ai derived gives C, one modus
-- ponens per premise.  The pc nodes about lists (LTL.5-States.State,
-- LTL.5-States.CompletePC) are such chains.

mpChain : (As : List Formula) -> (∀[ X ∈ As ] ⊢ X) -> ⊢ ⇒List As C -> ⊢ C
mpChain []       h d = d
mpChain (X ∷ Xs) h d = mpChain Xs (λ Y m -> h Y (there m)) (mp d (h X here))
