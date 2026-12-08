{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.2-Syntax.SkelLemmas -- how the skeleton evaluation evalSkel reads ⋁,
-- ⋀, literals and implication chains, under any reading ρ of the atoms.
--
-- These are the Boolean facts behind the pc nodes of the procedure: the
-- side condition of (PC) is a skeleton tautology, and each one is proved by
-- fixing ρ (the module block below) and reasoning with these lemmas.
-- Nothing here mentions states; the facts about chi and beta built on them
-- are LTL.5-States.Taut.
-- taut⋁Intro, taut⋁Elim and taut⋀Intro, the tautologies behind ⋁
-- introduction, (L5) and ⋀ introduction, are the complete pc side
-- conditions here.

module LTL.2-Syntax.SkelLemmas where

open import LTL.2-Syntax.Skel

------------------------------------------------------------------------
-- The formulas the pc nodes prove are built from these.

-- An implication chain  A1 ⇒ ... ⇒ An ⇒ C .
⇒List : List Formula -> Formula -> Formula
⇒List []       C = C
⇒List (A ∷ As) C = A ⇒ (⇒List As C)

-- The implication behind (L5),
--
--     (C1 ⇒ C) ⇒ ... ⇒ (Cn ⇒ C) ⇒ ((C1 ∨ ... ∨ Cn) ⇒ C).
⋁⇒Formula : List Formula -> Formula -> Formula
⋁⇒Formula Cs C = ⇒List (map (λ D -> D ⇒ C) Cs) (⋁ Cs ⇒ C)

-- The (K○) instances that carry the chain  D1 ⇒ ... ⇒ Dn ⇒ C  under ○ one
-- premise at a time:  ○ (Di ⇒ Ri) ⇒ ○ Di ⇒ ○ Ri , Ri the rest of the chain.
kSteps : List Formula -> Formula -> List Formula
kSteps []       C = []
kSteps (D ∷ Ds) C = (○ (D ⇒ ⇒List Ds C) ⇒ ○ D ⇒ ○ (⇒List Ds C)) ∷ kSteps Ds C

------------------------------------------------------------------------
-- Readings under one reading ρ of the atoms.

module _ (ρ : Formula -> Bool) where

  ----------------------------------------------------------------------
  -- ⋁ is true as soon as one disjunct is, ⋀ exactly when all conjuncts are.
  -- The empty ⋀ is ⊤ and the empty ⋁ is ⊥; a one-element list is its
  -- element.

  ⋁True : (Cs : List Formula) {C : Formula}
       -> C ∈ Cs -> evalSkel ρ C ≡ true
       -> evalSkel ρ (⋁ Cs) ≡ true
  ⋁True []           ()         e
  ⋁True (D ∷ [])     here       e = e
  ⋁True (D ∷ [])     (there ()) e
  ⋁True (D ∷ E ∷ Cs) here       e =
    ∨ᵇ-introˡ (evalSkel ρ D) (evalSkel ρ (⋁ (E ∷ Cs))) e
  ⋁True (D ∷ E ∷ Cs) (there m)  e =
    ∨ᵇ-introʳ (evalSkel ρ D) (evalSkel ρ (⋁ (E ∷ Cs))) (⋁True (E ∷ Cs) m e)

  ⋀True : (Cs : List Formula)
       -> (∀ⁱ[ C ∈ Cs ] evalSkel ρ C ≡ true)
       -> evalSkel ρ (⋀ Cs) ≡ true
  ⋀True []           h = refl
  ⋀True (D ∷ [])     h = h here
  ⋀True (D ∷ E ∷ Cs) h =
    ∧ᵇ-intro (evalSkel ρ D) (evalSkel ρ (⋀ (E ∷ Cs)))
             (h here) (⋀True (E ∷ Cs) (λ m -> h (there m)))

  ⋀ProjTrue : (Cs : List Formula) {C : Formula}
           -> C ∈ Cs -> evalSkel ρ (⋀ Cs) ≡ true
           -> evalSkel ρ C ≡ true
  ⋀ProjTrue []           ()         e
  ⋀ProjTrue (D ∷ [])     here       e = e
  ⋀ProjTrue (D ∷ [])     (there ()) e
  ⋀ProjTrue (D ∷ E ∷ Cs) here       e =
    ∧ᵇ-trueˡ (evalSkel ρ D) (evalSkel ρ (⋀ (E ∷ Cs))) e
  ⋀ProjTrue (D ∷ E ∷ Cs) (there m)  e =
    ⋀ProjTrue (E ∷ Cs) m (∧ᵇ-trueʳ (evalSkel ρ D) (evalSkel ρ (⋀ (E ∷ Cs))) e)

  -- (L5): walk the disjunction to a true disjunct and use the premise there.

  ⋁ElimTrue : (Cs : List Formula) (C : Formula)
           -> (∀ⁱ[ D ∈ Cs ] evalSkel ρ (D ⇒ C) ≡ true)
           -> evalSkel ρ (⋁ Cs) ≡ true -> evalSkel ρ C ≡ true
  ⋁ElimTrue []           C k ()
  ⋁ElimTrue (D ∷ [])     C k e = ⇒ᵇ-mp (evalSkel ρ D) (evalSkel ρ C) (k here) e
  ⋁ElimTrue (D ∷ E ∷ Ds) C k e =
    [ ⇒ᵇ-mp (evalSkel ρ D) (evalSkel ρ C) (k here)
    , ⋁ElimTrue (E ∷ Ds) C (λ m -> k (there m)) ]
      (∨ᵇ-true (evalSkel ρ D) (evalSkel ρ (⋁ (E ∷ Ds))) e)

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

  -- The chain under ○, its (K○) instances and each premise under ○ give
  -- the conclusion under ○: the skeleton reads each ○ X as an atom.

  kStepsRead : (Ds : List Formula) (C : Formula)
            -> (∀ⁱ[ X ∈ kSteps Ds C ] evalSkel ρ X ≡ true)
            -> evalSkel ρ (○ (⇒List Ds C)) ≡ true
            -> (∀[ D ∈ Ds ] evalSkel ρ (○ D) ≡ true)
            -> evalSkel ρ (○ C) ≡ true
  kStepsRead []       C hk hc hd = hc
  kStepsRead (D ∷ Ds) C hk hc hd =
    kStepsRead Ds C (λ m -> hk (there m))
      (⇒ᵇ-mp _ _ (⇒ᵇ-mp _ _ (hk here) hc) (hd D here))
      (λ D' m -> hd D' (there m))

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

taut⋁Elim : (Cs : List Formula) (C : Formula) -> Tautology (⋁⇒Formula Cs C)
taut⋁Elim Cs C ρ =
  ⇒Chain ρ (map (λ D -> D ⇒ C) Cs) (⋁ Cs ⇒ C) λ g ->
    ⇒ᵇ-intro (evalSkel ρ (⋁ Cs)) (evalSkel ρ C)
             (⋁ElimTrue ρ Cs C (λ mD -> g (∈-map⁺ (λ D -> D ⇒ C) mD)))

-- ⋁ introduction as one pc node: a disjunct implies the disjunction.

taut⋁Intro : (Cs : List Formula) {C : Formula} -> C ∈ Cs -> Tautology (C ⇒ ⋁ Cs)
taut⋁Intro Cs {C} m ρ =
  ⇒ᵇ-intro (evalSkel ρ C) (evalSkel ρ (⋁ Cs)) (⋁True ρ Cs m)

-- ⋀ introduction as one pc node: the conjuncts, as a chain, imply the
-- conjunction.

taut⋀Intro : (Cs : List Formula) -> Tautology (⇒List Cs (⋀ Cs))
taut⋀Intro Cs ρ = ⇒Chain ρ Cs (⋀ Cs) (⋀True ρ Cs)
