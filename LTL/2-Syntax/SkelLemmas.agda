{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.2-Syntax.SkelLemmas -- how the skeleton evaluation evalSkel reads ⋁,
-- ⋀, literals and implication chains, under any reading ρ of the atoms.
--
-- These are the Boolean facts behind the pc nodes of the procedure: the
-- side condition of (PC) is a skeleton tautology, and each one is proved by
-- fixing ρ (the module block below) and reasoning with these lemmas, then
-- turned into isTaut by isTaut-complete.  Nothing here mentions states; the
-- facts about chi and beta built on them are LTL.5-States.Taut.
-- taut⋁Intro and taut⋁Elim, the tautologies behind ⋁ introduction and (L5),
-- are the complete pc side conditions here.

module LTL.2-Syntax.SkelLemmas where

open import LTL.2-Syntax.Skel

------------------------------------------------------------------------
-- The formulas the pc nodes prove are built from these.

-- An implication chain  A1 ⇒ ... ⇒ An ⇒ C .
⇒List : List Formula -> Formula -> Formula
⇒List []       C = C
⇒List (A ∷ As) C = A ⇒ (⇒List As C)

infixl 20 _⇐_

_⇐_ : Formula -> Formula -> Formula
C ⇐ D = D ⇒ C

-- The implication behind (L5),
--
--     (C1 ⇒ C) ⇒ ... ⇒ (Cn ⇒ C) ⇒ ((C1 ∨ ... ∨ Cn) ⇒ C).
⋁⇒Formula : List Formula -> Formula -> Formula
⋁⇒Formula Cs C = ⇒List (map (C ⇐_) Cs) (⋁ Cs ⇒ C)

------------------------------------------------------------------------
-- Readings under one reading ρ of the atoms.

module _ (ρ : Formula -> Bool) where

  ----------------------------------------------------------------------
  -- ⋁ is true as soon as one disjunct is, ⋀ exactly when all conjuncts are.
  -- The empty ⋀ is ⊤, which is  var 0 ⇒ var 0 ; the empty ⋁ is ⊥ = ¬ ⊤; a
  -- one-element list is its element.  The skeleton reads C ∨ D = ¬ C ⇒ D
  -- and C ∧ D = ¬ (C ⇒ ¬ D).

  ⋁True : (Cs : List Formula) {C : Formula}
       -> C ∈ Cs -> evalSkel ρ C ≡ true
       -> evalSkel ρ (⋁ Cs) ≡ true
  ⋁True []           ()         e
  ⋁True (D ∷ [])     here       e = e
  ⋁True (D ∷ [])     (there ()) e
  ⋁True (D ∷ E ∷ Cs) here       e =
    ¬ᵇ⇒ᵇ-introˡ (evalSkel ρ D) (evalSkel ρ (⋁ (E ∷ Cs))) e
  ⋁True (D ∷ E ∷ Cs) (there m)  e =
    ⇒ᵇ-const (¬ᵇ evalSkel ρ D) (evalSkel ρ (⋁ (E ∷ Cs))) (⋁True (E ∷ Cs) m e)

  ⋀True : (Cs : List Formula)
       -> (∀ⁱ[ C ∈ Cs ] evalSkel ρ C ≡ true)
       -> evalSkel ρ (⋀ Cs) ≡ true
  ⋀True []           h = ⇒ᵇ-refl (evalSkel ρ (var zero))
  ⋀True (D ∷ [])     h = h here
  ⋀True (D ∷ E ∷ Cs) h =
    ¬ᵇ⇒ᵇ¬ᵇ-intro (evalSkel ρ D) (evalSkel ρ (⋀ (E ∷ Cs)))
                  (h here) (⋀True (E ∷ Cs) (λ m -> h (there m)))

  ⋀ProjTrue : (Cs : List Formula) {C : Formula}
           -> C ∈ Cs -> evalSkel ρ (⋀ Cs) ≡ true
           -> evalSkel ρ C ≡ true
  ⋀ProjTrue []           ()         e
  ⋀ProjTrue (D ∷ [])     here       e = e
  ⋀ProjTrue (D ∷ [])     (there ()) e
  ⋀ProjTrue (D ∷ E ∷ Cs) here       e =
    ¬ᵇ⇒ᵇ¬ᵇ-trueˡ (evalSkel ρ D) (evalSkel ρ (⋀ (E ∷ Cs))) e
  ⋀ProjTrue (D ∷ E ∷ Cs) (there m)  e =
    ⋀ProjTrue (E ∷ Cs) m (¬ᵇ⇒ᵇ¬ᵇ-trueʳ (evalSkel ρ D) (evalSkel ρ (⋀ (E ∷ Cs))) e)

  -- (L5): walk the disjunction to a true disjunct and use the premise there.

  ⋁ElimTrue : (Cs : List Formula) (C : Formula)
           -> (∀ⁱ[ D ∈ Cs ] evalSkel ρ (D ⇒ C) ≡ true)
           -> evalSkel ρ (⋁ Cs) ≡ true -> evalSkel ρ C ≡ true
  ⋁ElimTrue []           C k e =
    emptyElim (true≢false (trans (sym e)
                                 (cong ¬ᵇ_ (⇒ᵇ-refl (evalSkel ρ (var zero))))))
  ⋁ElimTrue (D ∷ [])     C k e = ⇒ᵇ-mp (evalSkel ρ D) (evalSkel ρ C) (k here) e
  ⋁ElimTrue (D ∷ E ∷ Ds) C k e =
    [ ⇒ᵇ-mp (evalSkel ρ D) (evalSkel ρ C) (k here)
    , ⋁ElimTrue (E ∷ Ds) C (λ m -> k (there m)) ]
      (¬ᵇ⇒ᵇ-true (evalSkel ρ D) (evalSkel ρ (⋁ (E ∷ Ds))) e)

  -- ⇒Chain: reading a chain as true is assuming its premises.

  ⇒Chain : (As : List Formula) (C : Formula)
        -> ((∀ⁱ[ A ∈ As ] evalSkel ρ A ≡ true)
              -> evalSkel ρ C ≡ true)
        -> evalSkel ρ (⇒List As C) ≡ true
  ⇒Chain []       C h = h (λ ())
  ⇒Chain (A ∷ As) C h =
    ⇒ᵇ-intro (evalSkel ρ A) (evalSkel ρ (⇒List As C))
             (λ eA -> ⇒Chain As C (λ g -> h (more eA g)))
    where
      more : evalSkel ρ A ≡ true
          -> (∀ⁱ[ X ∈ As ] evalSkel ρ X ≡ true)
          -> ∀ⁱ[ X ∈ A ∷ As ] evalSkel ρ X ≡ true
      more eA g here      = eA
      more eA g (there m) = g m

  ----------------------------------------------------------------------
  -- Literals: the literal of A at A's own value is true, and a true literal
  -- of A at b says that A reads as b.

  litTrue : (A : Formula) -> evalSkel ρ (lit A (evalSkel ρ A)) ≡ true
  litTrue A with evalSkel ρ A in e
  ... | true  = e
  ... | false = cong ¬ᵇ_ e

  litBit : (A : Formula) (b : Bool) -> evalSkel ρ (lit A b) ≡ true
        -> evalSkel ρ A ≡ b
  litBit A true  e = e
  litBit A false e = ¬ᵇ-true (evalSkel ρ A) e

  -- The literals of the row of ρ over atoms are true under ρ, since at an
  -- atom evalSkel ρ is ρ.

  litsRowOfTrue : (As : List Formula) -> (∀ⁱ[ X ∈ As ] isAtom X ≡ true)
               -> ∀ⁱ[ C ∈ lits (rowOf ρ As) ] evalSkel ρ C ≡ true
  litsRowOfTrue []       at ()
  litsRowOfTrue (X ∷ As) at here      =
    subst (λ b -> evalSkel ρ (lit X b) ≡ true) (evalSkel-atom ρ X (at here))
          (litTrue X)
  litsRowOfTrue (X ∷ As) at (there m) = litsRowOfTrue As (λ k -> at (there k)) m

  -- Conversely, if every literal of r is true under ρ, r and ρ agree on the
  -- atoms As: readingOf takes the first occurrence of X, whose literal fixes
  -- ρ X.

  litsRead : {As : List Formula} (r : Row As) -> (∀ⁱ[ X ∈ As ] isAtom X ≡ true)
          -> (∀ⁱ[ C ∈ lits r ] evalSkel ρ C ≡ true)
          -> ∀[ X ∈ As ] readingOf r X ≡ ρ X
  litsRead {B ∷ Bs} (b ▸ r) at h X m with B ≡ᶠ X in eq
  litsRead {B ∷ Bs} (b ▸ r) at h X m         | true  =
    subst (λ Y -> b ≡ ρ Y) (≡ᶠ-sound B X eq)
          (trans (sym (litBit B b (h here))) (evalSkel-atom ρ B (at here)))
  litsRead {B ∷ Bs} (b ▸ r) at h X here      | false =
    emptyElim (true≢false (trans (sym (≡ᶠ-refl B)) eq))
  litsRead {B ∷ Bs} (b ▸ r) at h X (there m) | false =
    litsRead r (λ k -> at (there k)) (λ k -> h (there k)) X m

------------------------------------------------------------------------
-- (L5) as one pc node.  ⋁⇒Formula is a tautology of its skeleton, so
-- betaElimPC (LTL.5-States.CompletePC) is one pc node with the n branches
-- discharged by modus ponens.

taut⋁Elim : (Cs : List Formula) (C : Formula) -> isTaut (⋁⇒Formula Cs C) ≡ true
taut⋁Elim Cs C =
  isTaut-complete (⋁⇒Formula Cs C) λ ρ ->
    ⇒Chain ρ (map (C ⇐_) Cs) (⋁ Cs ⇒ C) λ g ->
      ⇒ᵇ-intro (evalSkel ρ (⋁ Cs)) (evalSkel ρ C)
               (⋁ElimTrue ρ Cs C (λ mD -> g (∈-map⁺ (C ⇐_) mD)))

-- ⋁ introduction as one pc node: a disjunct implies the disjunction.

taut⋁Intro : (Cs : List Formula) {C : Formula} -> C ∈ Cs -> isTaut (C ⇒ ⋁ Cs) ≡ true
taut⋁Intro Cs {C} m =
  isTaut-complete (C ⇒ ⋁ Cs) λ ρ ->
    ⇒ᵇ-intro (evalSkel ρ C) (evalSkel ρ (⋁ Cs)) (⋁True ρ Cs m)
