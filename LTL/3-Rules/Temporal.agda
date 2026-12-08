{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.3-Rules.Temporal -- the derived temporal rules (D1)-(D6) the
-- procedure uses, and what the step lemma asks of ○ at a literal.
--
-- (D6) is the converse of the  □ A ⇒ A ∧ ○ □ A  half of (Exp); ¬□Persist
-- is its contrapositive under ○, the derivation behind (T3).  The halves of
-- (UExp) give Until's state instances and the derivations behind (T4) and
-- (T5).  The propositional glue is LTL.3-Rules.Prop's, one pc node per step.

module LTL.3-Rules.Temporal where

open import LTL.3-Rules.Prop public

-- The formulas the signatures below leave implicit.

private variable
  A B C : Formula

-- The variables of the schemes below.

private
  a b c d e : Formula
  a = var 0
  b = var 1
  c = var 2
  d = var 3
  e = var 4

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

------------------------------------------------------------------------
-- Reasoning under a boxed hypothesis □ C, which holds at every instant.
-- stepUnder discharges a premise C under ○ by □ C; indUnder is (Ind) with
-- such a step, □ C standing under (Ind)'s □ because it gives □ □ C.

□Twice : ⊢ □ A ⇒ □ □ A
□Twice = indRule □○□

stepUnder : ⊢ A ⇒ ○ (C ⇒ B) -> ⊢ □ C ⇒ A ⇒ ○ B
stepUnder f =
  mp (mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ [])
                       ((a ⇒ b) ⇒ (b ⇒ c ⇒ d) ⇒ (e ⇒ c) ⇒ e ⇒ a ⇒ d) refl) f)
         k○)
     □○

indUnder : ⊢ A ⇒ ○ (C ⇒ A) -> ⊢ □ C ⇒ A ⇒ □ A
indUnder f = ⇒Trans (⇒Trans □Twice (□Mono (stepUnder f))) ind

-- ○ ⊥ is refuted: ¬ ⊥ holds next, and (Lin) brings the negation out.
¬○⊥ : ⊢ ¬ ○ ⊥
¬○⊥ = mp linFwd (○Gen ¬⊥)

------------------------------------------------------------------------
-- (D6) contraposed: where □ A fails and A holds, □ A fails at the next
-- instant.  It is the derivation of (T3).
¬□Persist : ⊢ ¬ □ A ⇒ A ⇒ ○ ¬ □ A
¬□Persist =
  mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ [])
                   ((a ∧ b ⇒ c) ⇒ (¬ b ⇒ d) ⇒ ¬ c ⇒ a ⇒ d) refl)
         expConv)
     linBwd

------------------------------------------------------------------------
-- Until.  (UExp) unfolds A U B one step: B now, or A now and A U B next.
-- Its two halves give the facts about one instant and one step that the
-- state condition and the transitions (T4), (T5) are built on; each is one
-- pc node at a scheme over a = A, b = B, c = ○ (A U B), d = A U B (and, for
-- (T5), e = ○ ¬ (A U B)).

uexpFwd : ⊢ A U B ⇒ B ∨ (A ∧ ○ (A U B))
uexpFwd = mp ∧Fst uexp

uexpBwd : ⊢ B ∨ (A ∧ ○ (A U B)) ⇒ A U B
uexpBwd = mp ∧Snd uexp

-- The state instances: B now gives A U B, and A U B needs A or B now.
uNow : ⊢ B ⇒ A U B
uNow = mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ []) ((b ∨ a ∧ c ⇒ d) ⇒ b ⇒ d) refl) uexpBwd

uLocal : ⊢ A U B ⇒ A ∨ B
uLocal = mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ []) ((d ⇒ b ∨ a ∧ c) ⇒ d ⇒ a ∨ b) refl) uexpFwd

-- (T4): where A U B holds and B fails, A U B holds at the next instant.
uPersist : ⊢ A U B ⇒ ¬ B ⇒ ○ (A U B)
uPersist = mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ []) ((d ⇒ b ∨ a ∧ c) ⇒ d ⇒ ¬ b ⇒ c) refl) uexpFwd

-- (T5): where A U B fails and A holds, A U B fails at the next instant.
¬uPersist : ⊢ ¬ (A U B) ⇒ A ⇒ ○ ¬ (A U B)
¬uPersist =
  mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ [])
                   ((b ∨ a ∧ c ⇒ d) ⇒ (¬ c ⇒ e) ⇒ ¬ d ⇒ a ⇒ e) refl)
         uexpBwd)
     linBwd
