{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Taut -- Boolean facts about how the skeleton evaluation
-- reads chi and beta: the side conditions of the pc nodes built in
-- LTL.5-States.CompletePC, LTL.5-States.StepLemma and LTL.8-Procedures.Decide.
--
-- Every lemma fixes one reading ρ of the atoms (the module block below), so
-- each holds under every ρ, which is what Statement's Tautology asks; the
-- callers turn that into isTaut by isTaut-complete.  The general facts about
-- ⋁, ⋀ and literals are LTL.2-Syntax.SkelLemmas.
--
-- The central fact: ρ gives a valuation skelRow that reads every subformula
-- of P as ρ does, and it is a state as soon as the (S2) instances hold under
-- ρ.  So beta allStates is true under every reading satisfying (S2), which
-- is state completeness as a Boolean fact.  Conversely, a reading that makes
-- chi v true reads every subformula of P as v does (chiReads), so chi v
-- implies the literal of any subformula (tautProj).

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.Taut (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P using (Val; holdsIn)
open import LTL.5-States.State P

-- The instance □ A ⇒ A of (S2).
s2Formula : Formula -> Formula
s2Formula A = □ A ⇒ A

------------------------------------------------------------------------
-- Readings under one reading ρ of the atoms.

module _ (ρ : Formula -> Bool) where

  ----------------------------------------------------------------------
  -- (S2) holds under ρ at each B of As: □ B true implies B true.  It does
  -- not hold under every reading, since □ B and B are independent atoms, so
  -- it is a premise of the formula the pc node proves; □Chain is ⇒Chain at
  -- its instances.

  S2At : List Formula -> Set
  S2At As = ∀[ B ∈ As ] evalSkel ρ (□ B) ⇒ᵇ evalSkel ρ B ≡ true

  □Chain : (As : List Formula) (C : Formula)
        -> (S2At As -> evalSkel ρ C ≡ true)
        -> evalSkel ρ (⇒List (map s2Formula As) C) ≡ true
  □Chain As C h =
    ⇒Chain ρ (map s2Formula As) C (λ g -> h (λ B mB -> g (∈-map⁺ s2Formula mB)))

  ----------------------------------------------------------------------
  -- The valuation that ρ gives: P's own atoms read by ρ.  It reads every
  -- subformula of P as ρ does (rowOf-reads), and its chi is true under ρ.

  skelRow : Val
  skelRow = rowOf ρ (atoms P)

  chiTrue : evalSkel ρ (chi skelRow) ≡ true
  chiTrue = ⋀True ρ (lits skelRow) (litsRowOfTrue ρ (atoms P) (atomIsAtom P))

  ----------------------------------------------------------------------
  -- Conversely, a reading that makes chi v true reads every subformula of P
  -- as v does: the literals of chi v fix P's atoms (litsRead), and
  -- evalSkel-cong does the rest.  This holds for any v, state or not.

  chiReads : (v : Val) -> evalSkel ρ (chi v) ≡ true
          -> ∀[ A ∈ sub P ] holdsIn v A ≡ evalSkel ρ A
  chiReads v e =
    evalSkel-cong (readingOf v) ρ P
      (litsRead ρ v (atomIsAtom P) (λ k -> ⋀ProjTrue ρ (lits v) k e))

  ----------------------------------------------------------------------
  -- skelRow is a state, given (S2) under ρ at the arguments of □.

  s2Skel : S2At boxes -> ∀[ B ∈ boxes ] s2At skelRow B ≡ true
  s2Skel s2 B mB =
    trans (cong₂ _⇒ᵇ_ (rowOf-reads ρ P (□ B) m□)
                      (rowOf-reads ρ P B (sub-□ P m□)))
          (s2 B mB)
    where
      m□ : □ B ∈ sub P
      m□ = boxSub mB

  skelRow∈allStates : S2At boxes -> skelRow ∈ allStates
  skelRow∈allStates s2 =
    ∈-filter⁺ isState (rows (atoms P))
              (rows-complete (atoms P) skelRow)
              (all-intro (s2At skelRow) boxes (s2Skel s2))

  -- Hence beta allStates is true under any reading satisfying (S2):
  -- chi skelRow is a disjunct (skelRow∈allStates) and is true (chiTrue).

  betaSkel : S2At boxes -> evalSkel ρ (beta allStates) ≡ true
  betaSkel s2 =
    ⋁True ρ (map chi allStates) (∈-map⁺ chi (skelRow∈allStates s2)) chiTrue

------------------------------------------------------------------------
-- Projecting chi, as one node.  chi v has a literal per atom only, but
-- chi v ⇒ lit A (holdsIn v A) is a skeleton tautology for every A in sub P,
-- atom or not: a reading that makes chi v true reads A as v does (chiReads).

tautProj : (v : Val) -> ∀ⁱ[ A ∈ sub P ] isTaut ((chi v) ⇒ (litOf v A)) ≡ true
tautProj v {A} m =
  isTaut-complete ((chi v) ⇒ (litOf v A)) λ ρ ->
    ⇒ᵇ-intro (evalSkel ρ (chi v)) (evalSkel ρ (litOf v A))
             (λ e -> subst (λ b -> evalSkel ρ (lit A b) ≡ true)
                           (sym (chiReads ρ v e A m))
                           (litTrue ρ A))
