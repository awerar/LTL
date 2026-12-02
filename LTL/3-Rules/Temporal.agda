{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.3-Rules.Temporal -- the derived temporal rules (D1)-(D6) the
-- procedure uses, and what the step lemma asks of ○ at a literal.
--
-- (D6) is the converse of the  □ A ⇒ A ∧ ○ □ A  half of (Exp); ¬□Persist
-- is its contrapositive under ○, the derivation behind (T3).  The
-- propositional glue is LTL.3-Rules.Prop's, one pc node per step.

module LTL.3-Rules.Temporal where

open import LTL.3-Rules.Prop public

-- The formulas the signatures below leave implicit.

private variable
  A B C : Formula

-- The variables of the one scheme below.

private
  a b c d : Formula
  a = var 0
  b = var 1
  c = var 2
  d = var 3

------------------------------------------------------------------------
-- Projecting the two biconditional axioms: linFwd and linBwd are the forward
-- and backward halves of (Lin).

linFwd : ⊢ ○ ¬ A ⇒ ¬ ○ A
linFwd = mp ∧Fst lin

linBwd : ⊢ ¬ ○ A ⇒ ○ ¬ A
linBwd = mp ∧Snd lin

-- A literal of ○ A is ○ of the literal of A, uniformly in the bit c.
lit○ : (c : Bool) -> ⊢ C ⇒ lit (○ A) c -> ⊢ C ⇒ ○ (lit A c)
lit○ true  f = f
lit○ false f = ⇒Trans f linBwd

□Elim : ⊢ □ A ⇒ A
□Elim = ⇒Trans exp ∧Fst

□○ : ⊢ □ A ⇒ ○ A
□○ = ⇒Trans exp (⇒Trans ∧Snd ∧Fst)

□○□ : ⊢ □ A ⇒ ○ □ A
□○□ = ⇒Trans exp (⇒Trans ∧Snd ∧Snd)

------------------------------------------------------------------------
-- (D1), (D2), (D3)

○Gen : ⊢ A -> ⊢ ○ A
○Gen e = mp □○ (gen e)

○Mono : ⊢ A ⇒ B -> ⊢ ○ A ⇒ ○ B
○Mono e = mp k○ (○Gen e)

□Mono : ⊢ A ⇒ B -> ⊢ □ A ⇒ □ B
□Mono e = mp k□ (gen e)

------------------------------------------------------------------------
-- (D4) for conjunction, the direction (D6) needs: ∧Intro under ○, by (K○)
-- twice.

○∧Intro : ⊢ ○ A ⇒ ○ B ⇒ ○ (A ∧ B)
○∧Intro = ⇒Trans (mp k○ (○Gen ∧Intro)) k○

------------------------------------------------------------------------
-- (D5) and (D6)

indRule : ⊢ A ⇒ ○ A -> ⊢ A ⇒ □ A
indRule e = mp ind (gen e)

expConv : {A : Formula} -> ⊢ A ∧ ○ □ A ⇒ □ A
expConv {A} = ⇒Trans (indRule cTo○C) (□Mono ∧Fst)
  where
    cTo○C : ⊢ A ∧ ○ □ A ⇒ ○ (A ∧ ○ □ A)
    cTo○C = combine (⇒Trans ∧Snd (○Mono □Elim)) (⇒Trans ∧Snd (○Mono □○□))
                    ○∧Intro

-- (D6) contraposed: where □ A fails and A holds, □ A fails at the next
-- instant.  It is the derivation of (T3).
¬□Persist : {A : Formula} -> ⊢ ¬ □ A ⇒ A ⇒ ○ ¬ □ A
¬□Persist =
  mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ [])
                   ((a ∧ b ⇒ c) ⇒ (¬ b ⇒ d) ⇒ ¬ c ⇒ a ⇒ d) refl)
         expConv)
     linBwd
