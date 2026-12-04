{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Taut -- Boolean facts about how the skeleton evaluation
-- reads chi and beta: the side conditions of the pc nodes built in
-- LTL.5-States.CompletePC and LTL.5-States.StepLemma.
--
-- Every lemma fixes one reading ρ of the atoms (the module block below), so
-- each holds under every ρ, which is what Statement's Tautology asks.  The
-- general facts about ⋁, ⋀ and literals are LTL.2-Syntax.SkelLemmas.
--
-- The central fact: ρ gives a valuation skelRow that reads every subformula
-- of P as ρ does, and it is a state as soon as ρ reads the state instances
-- (□ A ⇒ A, B ⇒ A U B, A U B ⇒ A ∨ B) as true.  No valuation is enumerated:
-- the reading IS the state.  If ρ also meets what a step from v demands,
-- skelRow is a successor of v (tautStep, the step lemma); if ρ makes P true,
-- skelRow is in Ust, so it is in a refuted block (tautClose, the end of the
-- derivation).
-- Conversely, a reading that makes chi v true reads every subformula of P
-- as v does (chiReads), so chi v implies the literal of any subformula
-- (tautProj).

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.Taut (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P using (Val; holdsIn; _∩ˡ_; ∈-∩ˡ⁺)
open import LTL.5-States.State P
open import LTL.5-States.Step P
open import LTL.5-States.StateGraph P using (outs; ∈-outs⁺)
open import LTL.5-States.Closure P using (Ust; ustSeed)

------------------------------------------------------------------------
-- Readings under one reading ρ of the atoms.

module _ (ρ : Formula -> Bool) where

  ----------------------------------------------------------------------
  -- ρ meets the state condition: it reads every state instance as true.
  -- Not every reading does, since □ B and B, or A U B and its arguments,
  -- are independent atoms, so the condition is the premise of the formula
  -- the pc node proves; assumingState reads it off that premise.

  ReadsAsState : Set
  ReadsAsState = ∀[ X ∈ stateInstances ] evalSkel ρ X ≡ true

  assumingState : (C : Formula)
               -> (ReadsAsState -> evalSkel ρ C ≡ true)
               -> evalSkel ρ (stateCondition ⇒ C) ≡ true
  assumingState C h =
    ⇒ᵇ-intro (evalSkel ρ stateCondition) (evalSkel ρ C)
             (λ e -> h (λ X m -> ⋀ProjTrue ρ stateInstances m e))

  ----------------------------------------------------------------------
  -- The valuation that ρ gives: P's own atoms read by ρ.  It reads every
  -- subformula of P as ρ does (rowOf-reads), and its chi is true under ρ.

  skelRow : Val
  skelRow = rowOf ρ (atoms P)

  reads : ∀[ A ∈ sub P ] holdsIn skelRow A ≡ evalSkel ρ A
  reads = rowOf-reads ρ P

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
  -- skelRow is a state, given that ρ meets the state condition: each state
  -- instance is built from subformulas of P, which skelRow reads as ρ does.

  instanceReads : ∀[ X ∈ stateInstances ] holdsIn skelRow X ≡ evalSkel ρ X
  instanceReads X m with instanceKind m
  ... | ofBox A mA =
    cong₂ _⇒ᵇ_ (reads (□ A) (boxSub mA))
               (reads A (sub-□ P (boxSub mA)))
  ... | ofUntilNow A B mU =
    cong₂ _⇒ᵇ_ (reads B (sub-Uʳ P (untilSub mU)))
               (reads (A U B) (untilSub mU))
  ... | ofUntilLocal A B mU =
    cong₂ _⇒ᵇ_ (reads (A U B) (untilSub mU))
               (cong₂ _∨ᵇ_ (reads A (sub-Uˡ P (untilSub mU)))
                           (reads B (sub-Uʳ P (untilSub mU))))

  skelRowIsState : ReadsAsState -> ∀[ X ∈ stateInstances ] holdsIn skelRow X ≡ true
  skelRowIsState rs X m = trans (instanceReads X m) (rs X m)

  skelRow∈allStates : ReadsAsState -> skelRow ∈ allStates
  skelRow∈allStates rs =
    ∈-filter⁺ isState (rows (atoms P))
              (rows-complete (atoms P) skelRow)
              (all-intro (holdsIn skelRow) stateInstances (skelRowIsState rs))

  ----------------------------------------------------------------------
  -- skelRow meets the demands of a step from v (LTL.5-States.Step) that ρ
  -- meets, so it is a successor of v: each demand is a literal of a
  -- subformula of P, which skelRow reads as ρ does.

  litReads : (b : Bool) -> ∀ⁱ[ A ∈ sub P ] holdsIn skelRow (lit A b) ≡ evalSkel ρ (lit A b)
  litReads true  m = reads _ m
  litReads false m = cong ¬ᵇ_ (reads _ m)

  stepSkel : (v : Val) -> (∀ⁱ[ X ∈ demands v ] evalSkel ρ X ≡ true)
          -> step v skelRow ≡ true
  stepSkel v h =
    all-intro (holdsIn skelRow) (demands v) λ X m -> trans (demandReads X m) (h m)
    where
      demandReads : ∀[ X ∈ demands v ] holdsIn skelRow X ≡ evalSkel ρ X
      demandReads =
        forDemands v (λ X -> holdsIn skelRow X ≡ evalSkel ρ X)
          (λ B m -> litReads (holdsIn v (○ B)) (sub-○ P (nextSub m)))
          (λ A m -> litReads (holdsIn v (□ A)) (boxSub (∈-filter⁻ (boxDemanded v) boxes m)))
          (λ { (A , B) m ->
                 litReads (holdsIn v (A U B))
                          (untilSub (∈-filter⁻ (untilDemanded v) untils m)) })

------------------------------------------------------------------------
-- The step tautology: the state condition and the demands of a step from v
-- imply beta of the successors of v.  It is the side condition of the one
-- pc node of the step lemma.

stepFormula : Val -> Formula
stepFormula v =
  stateCondition ⇒ ⇒List (demands v) (beta (outs allStates v))

tautStep : (v : Val) -> Tautology (stepFormula v)
tautStep v ρ =
  assumingState ρ (⇒List (demands v) (beta (outs allStates v))) λ rs ->
  ⇒Chain ρ (demands v) _ λ h ->
  ⋁True ρ (map chi (outs allStates v))
        (∈-map⁺ chi (∈-outs⁺ allStates v (skelRow∈allStates ρ rs)
                                         (stepSkel ρ v h)))
        (chiTrue ρ)

------------------------------------------------------------------------
-- The closing tautology: given lists Cs covering Ust, the state condition
-- and the refutations of beta of each C (cut down to Ust) imply ¬ P.  A
-- reading making P true gives a state containing P, which lies in Ust
-- (ustSeed), so in some C, whose beta it makes true.

closeFormula : List (List Val) -> Formula
closeFormula Cs =
  stateCondition ⇒ ⇒List (map (λ C -> ¬ beta (C ∩ˡ Ust)) Cs) (¬ P)

tautClose : (Cs : List (List Val)) -> (∀[ z ∈ Ust ] ∃[ C ∈ Cs ] z ∈ C)
         -> Tautology (closeFormula Cs)
tautClose Cs cover ρ =
  assumingState ρ (⇒List (map (λ C -> ¬ beta (C ∩ˡ Ust)) Cs) (¬ P)) λ rs ->
  ⇒Chain ρ (map (λ C -> ¬ beta (C ∩ˡ Ust)) Cs) (¬ P) λ hc ->
  cong ¬ᵇ_ (refuteTrue (evalSkel ρ P) λ eP ->
    inBlock hc (skelRow ρ)
            (ustSeed (skelRow∈allStates ρ rs)
                     (trans (reads ρ P (sub-self P)) eP))
            (chiTrue ρ))
  where
    inBlock : (∀ⁱ[ X ∈ map (λ C -> ¬ beta (C ∩ˡ Ust)) Cs ] evalSkel ρ X ≡ true)
           -> (z : Val) -> z ∈ Ust -> evalSkel ρ (chi z) ≡ true -> Empty
    inBlock hc z mz ez with cover z mz
    ... | C , mC , zC =
      true≢false
        (trans (sym (⋁True ρ (map chi (C ∩ˡ Ust)) (∈-map⁺ chi (∈-∩ˡ⁺ Ust zC mz)) ez))
               (¬ᵇ-true _ (hc (∈-map⁺ (λ C -> ¬ beta (C ∩ˡ Ust)) mC))))

------------------------------------------------------------------------
-- Projecting chi, as one node.  chi v has a literal per atom only, but
-- chi v ⇒ lit A (holdsIn v A) is a skeleton tautology for every A in sub P,
-- atom or not: a reading that makes chi v true reads A as v does (chiReads).

tautProj : (v : Val) -> ∀ⁱ[ A ∈ sub P ] Tautology ((chi v) ⇒ (litOf v A))
tautProj v {A} m ρ =
  ⇒ᵇ-intro (evalSkel ρ (chi v)) (evalSkel ρ (litOf v A))
           (λ e -> subst (λ b -> evalSkel ρ (lit A b) ≡ true)
                         (sym (chiReads ρ v e A m))
                         (litTrue ρ A))
