{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.StepLemma -- the step lemma:
--
--   stepLemma : ⊢ (chi v) ⇒ ○ (beta (outs allStates v))
--
-- The successors of v are not enumerated.  The state condition and the
-- literals a step from v demands of its successor (demands,
-- LTL.5-States.Step) imply beta of the successors, a tautology (tautStep,
-- LTL.5-States.Taut) put under ○.  Each demand is met next by a fact, (T1)
-- to (T5) at one atom, whose premises chi v makes true.  So the facts, one
-- (K○) instance per demand and the chain under ○ give the lemma as one more
-- pc node (tautFacts).  A fact is the same theorem for every state with the
-- same bits, so a printed proof states it once, and each state costs a pc
-- node and three lines per demand.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.StepLemma (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.State P
open import LTL.5-States.Step P
open import LTL.5-States.StateGraph P using (outs)
open import LTL.5-States.Taut P using (tautProj; tautStep; tautFacts; stepPremises)

------------------------------------------------------------------------
-- The literal of any subformula, out of chi.  chi has a literal per atom
-- only, so this is one pc node (tautProj) rather than a projection.

chiProj : (v : Val) -> ∀ⁱ[ A ∈ sub P ] ⊢ (chi v) ⇒ (litOf v A)
chiProj v m = pc (tautProj v m)

-- The same, at the bit the state is known to have.

chiLit : (v : Val) {A : Formula} {b : Bool} -> A ∈ sub P -> holdsIn v A ≡ b
      -> ⊢ (chi v) ⇒ (lit A b)
chiLit v m e = subst (λ c -> ⊢ (chi v) ⇒ (lit _ c)) e (chiProj v m)

------------------------------------------------------------------------
-- A fact as printing describes it: what it is about, the fact, and its
-- derivation.

record FactNote : Set where
  constructor factNote
  field
    kind  : FactKind
    fact  : Formula
    proof : ⊢ fact

private
  -- map over a list, with each member's membership at hand
  mapIn : {X Y : Set} (xs : List X) -> (∀[ x ∈ xs ] Y) -> List Y
  mapIn []       f = []
  mapIn (x ∷ xs) f = f x here ∷ mapIn xs (λ y m -> f y (there m))

------------------------------------------------------------------------
-- The facts, and the step lemma.

private
  a b c d : Formula
  a = var 0
  b = var 1
  c = var 2
  d = var 3

module _ (v : Val) where

  private
    -- (T1): ○ B, resp. ¬ ○ B, gives the literal of B next.
    nextFactDerivable : ∀[ B ∈ nexts ] ⊢ nextFact v B
    nextFactDerivable B m with holdsIn v (○ B)
    ... | true  = pcScheme (_ ∷ []) (a ⇒ a) refl
    ... | false = linBwd

    -- (T2): □ A gives ○ □ A; (T3): ¬ □ A with A gives ○ ¬ □ A.  The bit of
    -- □ A says which, and A holds in the second case, where □ A is demanded.
    boxFactDerivable : ∀[ A ∈ demandedBoxes v ] ⊢ boxFact v A
    boxFactDerivable A m with holdsIn v (□ A) | filter-prop (boxDemanded v) boxes A m
    ... | true  | dem = mp (pcScheme (_ ∷ _ ∷ _ ∷ []) ((a ⇒ c) ⇒ a ⇒ b ⇒ c) refl) □○□
    ... | false | dem = subst (λ x -> ⊢ ¬ □ A ⇒ lit A x ⇒ ○ ¬ □ A) (sym dem) ¬□Persist

    -- (T4): A U B with ¬ B gives ○ (A U B); (T5): ¬ (A U B) with A gives
    -- ○ ¬ (A U B).  The bit of A U B says which, and where A U B is demanded
    -- B fails in the first case and A holds in the second.
    untilFactDerivable : ∀[ AB ∈ demandedUntils v ] ⊢ untilFact v AB
    untilFactDerivable (A , B) m
      with holdsIn v (A U B) | filter-prop (untilDemanded v) untils (A , B) m
    ... | true  | dem =
      subst (λ x -> ⊢ A U B ⇒ lit A (holdsIn v A) ⇒ lit B x ⇒ ○ (A U B))
            (sym ([ ¬ᵇ-true (holdsIn v B) , (λ ()) ] (∨ᵇ-true _ _ dem)))
            (mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ []) ((a ⇒ c ⇒ d) ⇒ a ⇒ b ⇒ c ⇒ d) refl)
                uPersist)
    ... | false | dem =
      subst (λ x -> ⊢ ¬ (A U B) ⇒ lit A x ⇒ lit B (holdsIn v B) ⇒ ○ ¬ (A U B))
            (sym dem)
            (mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ []) ((a ⇒ b ⇒ d) ⇒ a ⇒ b ⇒ c ⇒ d) refl)
                ¬uPersist)

  ----------------------------------------------------------------------
  -- The step lemma: the facts, the (K○) instances and the state-condition
  -- tautology under ○ discharge the premises of tautFacts.

  stepLemma : ⊢ (chi v) ⇒ ○ (beta (outs allStates v))
  stepLemma =
    shareEq (λ os -> ⊢ (chi v) ⇒ ○ (beta os)) (outs allStates v) λ os eos ->
    shareEq (λ _ -> ⊢ (chi v) ⇒ ○ (beta os)) (demands v) λ ds eds ->
    shareEq (λ _ -> ⊢ (chi v) ⇒ ○ (beta os)) (facts v) λ fs efs ->
    stepVia os ds fs eos eds efs
    where
      -- The derivation with the successors, demands and facts of v bound
      -- once (shareEq): the formulas of its nodes mention them by name.
      premisesVia : List Val -> List Formula -> List Formula -> List Formula
      premisesVia os ds fs = fs ++ kSteps ds (beta os) ++ (○ (⇒List ds (beta os)) ∷ [])

      -- The equations are not matched on (refl would put the terms back
      -- for the variables); only the pc side conditions are transported.
      stepVia : (os : List Val) (ds fs : List Formula)
             -> outs allStates v ≡ os -> demands v ≡ ds -> facts v ≡ fs
             -> ⊢ (chi v) ⇒ ○ (beta os)
      stepVia os ds fs eos eds efs = mpChain (premisesVia os ds fs) each (pc tautV)
        where
          tautV : Tautology (⇒List (premisesVia os ds fs) ((chi v) ⇒ ○ (beta os)))
          tautV =
            subst (λ f -> Tautology (⇒List (premisesVia os ds f) ((chi v) ⇒ ○ (beta os)))) efs
              (subst (λ d -> Tautology (⇒List (premisesVia os d (facts v)) ((chi v) ⇒ ○ (beta os)))) eds
                (subst (λ o -> Tautology (⇒List (premisesVia o (demands v) (facts v)) ((chi v) ⇒ ○ (beta o)))) eos
                  (tautFacts v)))

          stepV : Tautology (stateCondition ⇒ ⇒List ds (beta os))
          stepV =
            subst (λ d -> Tautology (stateCondition ⇒ ⇒List d (beta os))) eds
              (subst (λ o -> Tautology (stateCondition ⇒ ⇒List (demands v) (beta o))) eos
                (tautStep v))

          each : ∀[ X ∈ premisesVia os ds fs ] ⊢ X
          each X m with ∈-++⁻ fs _ m
          ... | inl mf =
            forKinds v (nextFact v) (boxFact v) (untilFact v) (λ Y -> ⊢ Y)
                     nextFactDerivable boxFactDerivable untilFactDerivable X
                     (subst (λ f -> X ∈ f) (sym efs) mf)
          ... | inr mr with ∈-++⁻ (kSteps ds (beta os)) _ mr
          ...   | inl mk         = kStepsDerivable ds (beta os) X mk
          ...   | inr here       = ○Gen (mp (pc stepV) stateConditionDerivable)
          ...   | inr (there ())

  ----------------------------------------------------------------------
  -- The facts of v with what each is about, for printing (off the proof
  -- path).

  factNotes : List FactNote
  factNotes =
    mapIn nexts (λ B m -> factNote (aboutNext B) _ (nextFactDerivable B m))
    ++ mapIn (demandedBoxes v)
         (λ A m -> factNote ((if holdsIn v (□ A) then boxHeld else boxFailed) A)
                            _ (boxFactDerivable A m))
    ++ mapIn (demandedUntils v)
         (λ { (A , B) m ->
                factNote ((if holdsIn v (A U B) then untilHeld else untilFailed) A B)
                         _ (untilFactDerivable (A , B) m) })
