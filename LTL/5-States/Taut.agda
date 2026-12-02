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
-- as true.  No valuation is enumerated: the reading IS the state.  If ρ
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
  -- ρ meets the state condition at each B of As: it reads stateInstance B,
  -- □ B ⇒ B, as true.  Not every reading does, since □ B and B are
  -- independent atoms, so the instances are premises of the formula the pc
  -- node proves; □Chain is ⇒Chain at them.

  ReadsAsState : List Formula -> Set
  ReadsAsState As = ∀[ B ∈ As ] evalSkel ρ (stateInstance B) ≡ true

  □Chain : (As : List Formula) (C : Formula)
        -> (ReadsAsState As -> evalSkel ρ C ≡ true)
        -> evalSkel ρ (⇒List (map stateInstance As) C) ≡ true
  □Chain As C h =
    ⇒Chain ρ (map stateInstance As) C
           (λ g -> h (λ B mB -> g (∈-map⁺ stateInstance mB)))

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
  -- skelRow is a state, given that ρ meets the state condition at the
  -- arguments of □.

  skelRowIsState : ReadsAsState boxes -> ∀[ B ∈ boxes ] stateAt skelRow B ≡ true
  skelRowIsState rs B mB =
    trans (cong₂ _⇒ᵇ_ (rowOf-reads ρ P (□ B) m□)
                      (rowOf-reads ρ P B (sub-□ P m□)))
          (rs B mB)
    where
      m□ : □ B ∈ sub P
      m□ = boxSub mB

  skelRow∈allStates : ReadsAsState boxes -> skelRow ∈ allStates
  skelRow∈allStates rs =
    ∈-filter⁺ isState (rows (atoms P))
              (rows-complete (atoms P) skelRow)
              (all-intro (stateAt skelRow) boxes (skelRowIsState rs))

  ----------------------------------------------------------------------
  -- skelRow meets the demands of a step from v (LTL.5-States.Step), so it is
  -- a successor of v: (T1) by the bit nextDemand fixes, (T2) and (T3) by the
  -- bit boxDemand fixes where the condition applies, and at once where it
  -- does not.

  reads : ∀[ A ∈ sub P ] holdsIn skelRow A ≡ evalSkel ρ A
  reads = rowOf-reads ρ P

  module _ (v : Val)
           (hn : ∀ⁱ[ X ∈ map (nextDemand v) nexts ] evalSkel ρ X ≡ true)
           (hb : ∀ⁱ[ X ∈ map (boxDemand v) (demandedBoxes v) ] evalSkel ρ X ≡ true)
           where

    private
      boxRead : (A : Formula) -> A ∈ boxes -> boxDemanded v A ≡ true
             -> holdsIn skelRow (□ A) ≡ holdsIn v (□ A)
      boxRead A m dem =
        trans (reads (□ A) (boxSub m))
              (litBit ρ (□ A) (holdsIn v (□ A))
                      (hb (∈-map⁺ (boxDemand v)
                                  (∈-filter⁺ (boxDemanded v) boxes m dem))))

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

    stepSkel : step v skelRow ≡ true
    stepSkel =
      ∧ᵇ-intro (t1All v skelRow) (t2All v skelRow ∧ᵇ t3All v skelRow)
        (all-intro (t1At v skelRow) nexts t1)
        (∧ᵇ-intro (t2All v skelRow) (t3All v skelRow)
                  (all-intro (t2At v skelRow) boxes t2)
                  (all-intro (t3At v skelRow) boxes t3))

------------------------------------------------------------------------
-- The step tautology: the state instances and the demands of a step from v
-- imply beta of the successors of v.  It is the side condition of the one
-- pc node of the step lemma.

stepFormula : Val -> Formula
stepFormula v =
  ⇒List (map stateInstance boxes)
    (⇒List (map (nextDemand v) nexts)
      (⇒List (map (boxDemand v) (demandedBoxes v))
        (beta (outs allStates v))))

tautStep : (v : Val) -> isTaut (stepFormula v) ≡ true
tautStep v =
  isTaut-complete (stepFormula v) λ ρ ->
    □Chain ρ boxes _ λ rs ->
    ⇒Chain ρ (map (nextDemand v) nexts) _ λ hn ->
    ⇒Chain ρ (map (boxDemand v) (demandedBoxes v)) _ λ hb ->
    ⋁True ρ (map chi (outs allStates v))
          (∈-map⁺ chi (∈-outs⁺ allStates v (skelRow∈allStates ρ rs)
                                           (stepSkel ρ v hn hb)))
          (chiTrue ρ)

------------------------------------------------------------------------
-- The closing tautology: given lists Cs covering Ust, the state instances
-- and the refutations of beta of each C (cut down to Ust) imply ¬ P.  A
-- reading making P true gives a state containing P, which lies in Ust
-- (ustSeed), so in some C, whose beta it makes true.

closeFormula : List (List Val) -> Formula
closeFormula Cs =
  ⇒List (map stateInstance boxes)
    (⇒List (map (λ C -> ¬ beta (C ∩ˡ Ust)) Cs) (¬ P))

tautClose : (Cs : List (List Val)) -> (∀[ z ∈ Ust ] ∃[ C ∈ Cs ] z ∈ C)
         -> isTaut (closeFormula Cs) ≡ true
tautClose Cs cover =
  isTaut-complete (closeFormula Cs) λ ρ ->
    □Chain ρ boxes _ λ rs ->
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
