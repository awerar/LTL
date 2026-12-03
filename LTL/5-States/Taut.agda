{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Taut -- Boolean facts about how the skeleton evaluation
-- reads chi and beta: the side conditions of the pc nodes built in
-- LTL.5-States.CompletePC and LTL.5-States.StepLemma.
--
-- Every lemma fixes one reading ρ of the atoms (the module block below), so
-- each holds under every ρ, which is what Statement's Tautology asks; the
-- callers turn that into isTaut by isTaut-complete.  The general facts about
-- ⋁, ⋀ and literals are LTL.2-Syntax.SkelLemmas.
--
-- The central fact: ρ gives a valuation skelRow that reads every subformula
-- of P as ρ does, and it is a state as soon as ρ reads the state instances
-- (□ A ⇒ A, B ⇒ A U B, A U B ⇒ A ∨ B) as true.  No valuation is enumerated: the reading IS the state.  If ρ
-- also meets what a step from v demands, skelRow is a successor of v
-- (tautStep, the step lemma); if ρ makes P true, skelRow is in Ust, so it
-- is in a refuted block (tautClose, the end of the derivation).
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
  -- are independent atoms, so the instances are premises of the formula the
  -- pc node proves; instanceChain is ⇒Chain at them.

  ReadsAsState : Set
  ReadsAsState = ∀[ X ∈ stateInstances ] evalSkel ρ X ≡ true

  instanceChain : (C : Formula)
               -> (ReadsAsState -> evalSkel ρ C ≡ true)
               -> evalSkel ρ (⇒List stateInstances C) ≡ true
  instanceChain C h = ⇒Chain ρ stateInstances C (λ g -> h (λ X mX -> g mX))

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
  -- skelRow is a state, given that ρ meets the state condition: each state
  -- instance is built from subformulas of P, which skelRow reads as ρ does.

  instanceReads : ∀[ X ∈ stateInstances ] holdsIn skelRow X ≡ evalSkel ρ X
  instanceReads X m with instanceKind m
  ... | ofBox A mA =
    cong₂ _⇒ᵇ_ (rowOf-reads ρ P (□ A) (boxSub mA))
               (rowOf-reads ρ P A (sub-□ P (boxSub mA)))
  ... | ofUntilNow A B mU =
    cong₂ _⇒ᵇ_ (rowOf-reads ρ P B (sub-UR P (untilSub mU)))
               (rowOf-reads ρ P (A U B) (untilSub mU))
  ... | ofUntilLocal A B mU =
    cong₂ _⇒ᵇ_ (rowOf-reads ρ P (A U B) (untilSub mU))
               (cong₂ _∨ᵇ_ (rowOf-reads ρ P A (sub-UL P (untilSub mU)))
                           (rowOf-reads ρ P B (sub-UR P (untilSub mU))))

  skelRowIsState : ReadsAsState -> ∀[ X ∈ stateInstances ] holdsIn skelRow X ≡ true
  skelRowIsState rs X m = trans (instanceReads X m) (rs X m)

  skelRow∈allStates : ReadsAsState -> skelRow ∈ allStates
  skelRow∈allStates rs =
    ∈-filter⁺ isState (rows (atoms P))
              (rows-complete (atoms P) skelRow)
              (all-intro (holdsIn skelRow) stateInstances (skelRowIsState rs))

  ----------------------------------------------------------------------
  -- skelRow meets the demands of a step from v (LTL.5-States.Step), so it is
  -- a successor of v: (T1) by the bit nextDemand fixes, (T2) and (T3) by the
  -- bit boxDemand fixes and (T4) and (T5) by the bit untilDemand fixes, where
  -- the condition applies, and at once where it does not.

  reads : ∀[ A ∈ sub P ] holdsIn skelRow A ≡ evalSkel ρ A
  reads = rowOf-reads ρ P

  module _ (v : Val)
           (hn : ∀ⁱ[ X ∈ map (nextDemand v) nexts ] evalSkel ρ X ≡ true)
           (hb : ∀ⁱ[ X ∈ map (boxDemand v) (demandedBoxes v) ] evalSkel ρ X ≡ true)
           (hu : ∀ⁱ[ X ∈ map (untilDemand v) (demandedUntils v) ] evalSkel ρ X ≡ true)
           where

    private
      boxRead : (A : Formula) -> A ∈ boxes -> boxDemanded v A ≡ true
             -> holdsIn skelRow (□ A) ≡ holdsIn v (□ A)
      boxRead A m dem =
        trans (reads (□ A) (boxSub m))
              (litBit ρ (□ A) (holdsIn v (□ A))
                      (hb (∈-map⁺ (boxDemand v)
                                  (∈-filter⁺ (boxDemanded v) boxes m dem))))

      untilRead : (A B : Formula) -> (A , B) ∈ untils -> untilDemanded v (A , B) ≡ true
               -> holdsIn skelRow (A U B) ≡ holdsIn v (A U B)
      untilRead A B m dem =
        trans (reads (A U B) (untilSub m))
              (litBit ρ (A U B) (holdsIn v (A U B))
                      (hu (∈-map⁺ (untilDemand v)
                                  (∈-filter⁺ (untilDemanded v) untils m dem))))

      t1 : ∀[ B ∈ nexts ] holdsIn v (○ B) ⇔ᵇ holdsIn skelRow B ≡ true
      t1 B m =
        subst (λ y -> holdsIn v (○ B) ⇔ᵇ y ≡ true)
              (sym (trans (reads B (sub-○ P (nextSub m)))
                          (litBit ρ B (holdsIn v (○ B))
                                  (hn (∈-map⁺ (nextDemand v) m)))))
              (⇔ᵇ-refl (holdsIn v (○ B)))

      t2 : ∀[ A ∈ boxes ] holdsIn v (□ A) ⇒ᵇ holdsIn skelRow (□ A) ≡ true
      t2 A m with holdsIn v (□ A) in e
      ... | true  =
        trans (boxRead A m (∨ᵇ-introˡ (holdsIn v (□ A)) (holdsIn v A) e)) e
      ... | false = refl

      t3 : ∀[ A ∈ boxes ]
             ¬ᵇ holdsIn v (□ A) ∧ᵇ holdsIn v A ⇒ᵇ ¬ᵇ holdsIn skelRow (□ A) ≡ true
      t3 A m with holdsIn v (□ A) in e | holdsIn v A in ea
      ... | true  | _     = refl
      ... | false | false = refl
      ... | false | true  =
        cong ¬ᵇ_ (trans (boxRead A m (∨ᵇ-introʳ (holdsIn v (□ A)) (holdsIn v A) ea))
                        e)

      t4 : ∀[ AB ∈ untils ] t4At v skelRow AB ≡ true
      t4 (A , B) m with holdsIn v (A U B) in e | holdsIn v B in eb
      ... | false | _     = refl
      ... | true  | true  = refl
      ... | true  | false =
        trans (untilRead A B m
                 (∨ᵇ-introˡ _ _ (∧ᵇ-intro (holdsIn v (A U B)) (¬ᵇ holdsIn v B)
                                          e (cong ¬ᵇ_ eb))))
              e

      t5 : ∀[ AB ∈ untils ] t5At v skelRow AB ≡ true
      t5 (A , B) m with holdsIn v (A U B) in e | holdsIn v A in ea
      ... | true  | _     = refl
      ... | false | false = refl
      ... | false | true  =
        cong ¬ᵇ_ (trans (untilRead A B m
                           (∨ᵇ-introʳ (holdsIn v (A U B) ∧ᵇ ¬ᵇ holdsIn v B) _
                                      (∧ᵇ-intro (¬ᵇ holdsIn v (A U B)) (holdsIn v A)
                                                (cong ¬ᵇ_ e) ea)))
                        e)

    stepSkel : step v skelRow ≡ true
    stepSkel =
      ∧ᵇ-intro (t1All v skelRow) _ (all-intro (t1At v skelRow) nexts t1)
      (∧ᵇ-intro (t2All v skelRow) _ (all-intro (t2At v skelRow) boxes t2)
      (∧ᵇ-intro (t3All v skelRow) _ (all-intro (t3At v skelRow) boxes t3)
      (∧ᵇ-intro (t4All v skelRow) _ (all-intro (t4At v skelRow) untils t4)
                (all-intro (t5At v skelRow) untils t5))))

------------------------------------------------------------------------
-- The step tautology: the state instances and the demands of a step from v
-- imply beta of the successors of v.  It is the side condition of the one
-- pc node of the step lemma.

stepFormula : Val -> Formula
stepFormula v =
  ⇒List stateInstances
    (⇒List (map (nextDemand v) nexts)
      (⇒List (map (boxDemand v) (demandedBoxes v))
        (⇒List (map (untilDemand v) (demandedUntils v))
          (beta (outs allStates v)))))

tautStep : (v : Val) -> isTaut (stepFormula v) ≡ true
tautStep v =
  isTaut-complete (stepFormula v) λ ρ ->
    instanceChain ρ _ λ rs ->
    ⇒Chain ρ (map (nextDemand v) nexts) _ λ hn ->
    ⇒Chain ρ (map (boxDemand v) (demandedBoxes v)) _ λ hb ->
    ⇒Chain ρ (map (untilDemand v) (demandedUntils v)) _ λ hu ->
    ⋁True ρ (map chi (outs allStates v))
          (∈-map⁺ chi (∈-outs⁺ allStates v (skelRow∈allStates ρ rs)
                                           (stepSkel ρ v hn hb hu)))
          (chiTrue ρ)

------------------------------------------------------------------------
-- The closing tautology: given lists Cs covering Ust, the state instances
-- and the refutations of beta of each C (cut down to Ust) imply ¬ P.  A
-- reading making P true gives a state containing P, which lies in Ust
-- (ustSeed), so in some C, whose beta it makes true.

closeFormula : List (List Val) -> Formula
closeFormula Cs =
  ⇒List stateInstances
    (⇒List (map (λ C -> ¬ beta (C ∩ˡ Ust)) Cs) (¬ P))

tautClose : (Cs : List (List Val)) -> (∀[ z ∈ Ust ] ∃[ C ∈ Cs ] z ∈ C)
         -> isTaut (closeFormula Cs) ≡ true
tautClose Cs cover =
  isTaut-complete (closeFormula Cs) λ ρ ->
    instanceChain ρ _ λ rs ->
    ⇒Chain ρ (map (λ C -> ¬ beta (C ∩ˡ Ust)) Cs) (¬ P) λ hc ->
    cong ¬ᵇ_ (refuteTrue (evalSkel ρ P) λ eP ->
      inBlock ρ hc (skelRow ρ)
              (ustSeed (skelRow∈allStates ρ rs)
                       (trans (reads ρ P (sub-self P)) eP))
              (chiTrue ρ))
  where
    inBlock : (ρ : Formula -> Bool)
           -> (∀ⁱ[ X ∈ map (λ C -> ¬ beta (C ∩ˡ Ust)) Cs ] evalSkel ρ X ≡ true)
           -> (z : Val) -> z ∈ Ust -> evalSkel ρ (chi z) ≡ true -> Empty
    inBlock ρ hc z mz ez with cover z mz
    ... | C , mC , zC =
      true≢false
        (trans (sym (⋁True ρ (map chi (C ∩ˡ Ust)) (∈-map⁺ chi (∈-∩ˡ⁺ Ust zC mz)) ez))
               (¬ᵇ-true _ (hc (∈-map⁺ (λ C -> ¬ beta (C ∩ˡ Ust)) mC))))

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
