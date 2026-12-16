{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.2-Syntax.Deriv -- derivability ⊢ A: the five temporal axiom schemes of
-- the system L and the two of Until, (UExp) (unfolding) and (UEv) (A U B
-- promises B), modus ponens, generalisation, and the rule (PC), which stands
-- for all of propositional logic.  The datatype is LTL.Statement's, so the
-- derivations decide builds are the ones the trusted statement talks about.
--
-- (PC)'s side condition there is Tautology A: A is true under every reading
-- of its atoms, extended to the connectives by evalSkel.  The procedure
-- proves it directly for its facts about chi and beta (LTL.5-States.Taut),
-- and by the decidable test isTaut for the small schemes of
-- LTL.3-Rules.Prop (pcScheme); soundness reads it back at one compositional
-- reading (tautologyHolds).
--
-- (PC) is what keeps the generated derivations short: every propositional
-- step is one pc node, at an instance of a scheme (pcScheme) or at a
-- tautology about chi and beta (LTL.5-States.Taut), and only the temporal
-- axioms and rules appear as themselves.

module LTL.2-Syntax.Deriv where

open import LTL.2-Syntax.Skel public
import LTL.Statement as S

-- ⊢ A  says that A is derivable.  ⊢ binds looser than every formula
-- connective, so  ⊢ □ A ⇒ A  is  ⊢ (□ A ⇒ A).

open S public
  using (⊢_; k□; k○; exp; ind; lin; uexp; uev; mp; gen; pc)

------------------------------------------------------------------------
-- (PC) at an instance of a scheme S (LTL.2-Syntax.Skel): S is checked once,
-- and the instance is one pc node.  Every propositional rule of
-- LTL.3-Rules.Prop is one, with S checked by refl.

pcScheme : (σ : List Formula) (S : Formula) -> isTaut S ≡ true
        -> ⊢ instantiate σ S
pcScheme σ S e = pc (instantiate-taut σ S (isTaut-sound S e))

-- A Tautology is true under any reading f compositional on the connectives,
-- since f is its own evalSkel.

tautologyHolds : (f : Formula -> Bool)
              -> f ⊤ ≡ true -> f ⊥ ≡ false
              -> ((X : Formula) -> f (¬ X) ≡ ¬ᵇ f X)
              -> ((X Y : Formula) -> f (X ⇒ Y) ≡ f X ⇒ᵇ f Y)
              -> ((X Y : Formula) -> f (X ⇔ Y) ≡ f X ⇔ᵇ f Y)
              -> ((X Y : Formula) -> f (X ∧ Y) ≡ f X ∧ᵇ f Y)
              -> ((X Y : Formula) -> f (X ∨ Y) ≡ f X ∨ᵇ f Y)
              -> (A : Formula) -> Tautology A -> f A ≡ true
tautologyHolds f ft ff fn fi fe fa fo A t =
  trans (sym (evalSkel-agree f ft ff fn fi fe fa fo A)) (t f)
