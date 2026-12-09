{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.Tests.PrettyTests -- the exact text LTL.9-Display.Pretty prints,
-- checked by refl: a short derivation, a proof with its sketch, the flat
-- print, a one-axiom proof, the notes on transitions, formulas with their
-- abbreviations, and a countermodel.  These checks change whenever the
-- printer's wording does, which is why they are kept apart from the others.

module LTL.Tests.PrettyTests where

open import LTL.9-Display.Pretty
open import LTL.9-Display.Outline using (transitionWords; aboutNext; boxHeld; boxFailed; untilHeld; untilFailed)
open import LTL.Tests.Formulas

------------------------------------------------------------------------
-- The printer on a short derivation, the forward half of (Lin) at p, on the
-- connectives and abbreviations, and on a countermodel.  A pc node with the
-- modus ponens that discharges its premise is one line, and an axiom
-- instance that one line cites is named there instead: PC Lin.

linFwd-printed : renderDeriv (linFwd {pv}) ≡
  "⊢ ○ ¬ p ⇒ ¬ ○ p\n\n1  PC Lin  ○ ¬ p ⇒ ¬ ○ p\n"
linFwd-printed = refl

-- benAri is the (T2) transition the step lemma derives for its one state, so
-- the printed proof stops there, at that transition with its note: only the
-- lines the conclusion rests on are printed.  The organised print names the
-- state and gives the plan; the flat one is the bare derivation.

benAri-printed : prove benAri ≡
  "⊢ □ p ⇒ ○ □ p\n\nSize: 1 line.\n\nSuppose some model satisfies ¬ (□ p ⇒ ○ □ p).  Its first instant\nsatisfies a state containing it, and each later instant a successor of\nthe state before; so every instant satisfies this state:\n\n  χ₁, which contains □ p, p, ¬ ○ □ p\n\nWhere each state can go at the next instant (its successors):\n  χ₁   →  nothing\n\nNone of them can start a model.  In the order the proof removes them:\n  1. χ₁ has no successor, so it cannot start a model\n\nSo no model satisfies ¬ (□ p ⇒ ○ □ p), and □ p ⇒ ○ □ p is valid.\nThe derivation below proves each step; χᵢ names the state of row i.\n\nTransitions: what each state demands of the next\n1  PC Exp  □ p ⇒ ○ □ p    -- □ p carries over to the next state\n"
benAri-printed = refl

benAri-printed-flat : proveFlat benAri ≡
  "⊢ □ p ⇒ ○ □ p\n\nSize: 1 line.\n\n1  PC Exp  □ p ⇒ ○ □ p\n"
benAri-printed-flat = refl

-- A formula whose proof is one axiom instance, uEv by (UEv): no sketch or
-- headings.

uEv-printed : prove uEv ≡
  "⊢ p U q ⇒ ◇ q\n\nSize: 1 line.\n\nIt is an instance of the axiom UEv, so its proof is that line.\n\n1  UEv  p U q ⇒ ◇ q\n"
uEv-printed = refl

-- A transition is noted by what it says, not by its rule.

transition-notes :
  map (λ k -> noteText [] [] [] (transitionWords k))
    (aboutNext (pv) ∷ boxHeld (pv) ∷ boxFailed (pv)
     ∷ untilHeld (pv) (qv) ∷ untilFailed (pv) (qv) ∷ []) ≡
  "what ○ p says of the next state"
  ∷ "□ p carries over to the next state"
  ∷ "¬ □ p carries over while p holds"
  ∷ "p U q carries over while q fails"
  ∷ "¬ (p U q) carries over while p holds"
  ∷ []
transition-notes = refl

formulas-printed :
  showFormula (□ pv ⇒ pv ∧ ○ pv ∧ ○ □ pv)
   ∷ showFormula (◇ pv ∧ ◇ qv ⇒ ◇ (pv ∧ qv))
   ∷ showFormula (○ ¬ pv ⇔ ¬ ○ pv)
   ∷ showFormula (¬ pv ⇒ qv)
   ∷ showFormula (¬ (pv ⇒ qv))
   ∷ showFormula (pv ∧ qv ∨ rv ⇒ ⊥)
   ∷ showFormula ((pv ∨ qv) ∧ ¬ (rv ∧ ⊤))
   ∷ showFormulaRaw (◇ pv)
   ∷ showFormula (pv U qv ⇒ ◇ qv)
   ∷ showFormula ((pv U qv) U ¬ (rv U pv))
   ∷ [] ≡
     "□ p ⇒ p ∧ ○ p ∧ ○ □ p"
   ∷ "◇ p ∧ ◇ q ⇒ ◇ (p ∧ q)"
   ∷ "○ ¬ p ⇔ ¬ ○ p"
   ∷ "¬ p ⇒ q"
   ∷ "¬ (p ⇒ q)"
   ∷ "p ∧ q ∨ r ⇒ ⊥"
   ∷ "(p ∨ q) ∧ ¬ (r ∧ ⊤)"
   ∷ "¬ □ ¬ p"
   ∷ "p U q ⇒ ◇ q"
   ∷ "(p U q) U ¬ (r U p)"
   ∷ []
formulas-printed = refl

pb2-printed : prove pb2 ≡
  "⊬ p ⇒ □ p\n\nCountermodel: the formula is false at time 0.  Variables true at each time:\n    0  {p}\n    1  {}\n    2  {p}\nthen repeating forever:\n    3  {p}\n  (back to time 3)\n"
pb2-printed = refl
