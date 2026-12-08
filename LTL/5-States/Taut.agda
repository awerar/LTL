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
-- skelRow is in Ust, so among the refuted states (tautClose, the end of the
-- derivation).  Refuted lists are combined by a covering (tautSucc,
-- tautJoin).
-- Conversely, a reading that makes chi v true reads every subformula of P
-- as v does (chiReads), so chi v implies the literal of any subformula
-- (tautProj).

open import LTL.2-Syntax.Formula using (Formula)

module LTL.5-States.Taut (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P using (Val; holdsIn)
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

  -- So chi v makes the literal at v of every subformula of P true.

  litOfTrue : (v : Val) -> evalSkel ρ (chi v) ≡ true
           -> ∀[ Y ∈ sub P ] evalSkel ρ (litOf v Y) ≡ true
  litOfTrue v e Y m =
    subst (λ b -> evalSkel ρ (lit Y b) ≡ true) (sym (chiReads v e Y m)) (litTrue ρ Y)

  ----------------------------------------------------------------------
  -- A fact read true, under chi v, gives its demand next; so the facts of v
  -- give every demand of v next.

  factRead : (v : Val) (pre : List Formula) (X : Formula) -> pre ⊆ sub P
          -> evalSkel ρ (chi v) ≡ true -> evalSkel ρ (factOf v pre X) ≡ true
          -> evalSkel ρ (○ X) ≡ true
  factRead v []        X inSub e f = f
  factRead v (Y ∷ pre) X inSub e f =
    factRead v pre X (⊆-tail inSub) e (⇒ᵇ-mp _ _ f (litOfTrue v e Y (inSub Y here)))

  demandsNext : (v : Val) -> evalSkel ρ (chi v) ≡ true
             -> (∀ⁱ[ F ∈ facts v ] evalSkel ρ F ≡ true)
             -> ∀[ D ∈ demands v ] evalSkel ρ (○ D) ≡ true
  demandsNext v e hf =
    forDemands v (λ D -> evalSkel ρ (○ D) ≡ true)
      (λ B m ->
         factRead v (○ B ∷ []) (nextDemand v B) (∷-⊆ (nextSub m) (λ _ ())) e
           (hf (∈-++⁺ˡ (map (nextFact v) nexts) _ (∈-map⁺ (nextFact v) m))))
      (λ A m ->
         let mA = boxSub (∈-filter⁻ (boxDemanded v) boxes m) in
         factRead v (□ A ∷ A ∷ []) (boxDemand v A)
           (∷-⊆ mA (∷-⊆ (sub-□ P mA) (λ _ ()))) e
           (hf (∈-++⁺ʳ (map (nextFact v) nexts) _
                  (∈-++⁺ˡ (map (boxFact v) (demandedBoxes v)) _ (∈-map⁺ (boxFact v) m)))))
      (λ { (A , B) m ->
         let mU = untilSub (∈-filter⁻ (untilDemanded v) untils m) in
         factRead v (A U B ∷ A ∷ B ∷ []) (untilDemand v (A , B))
           (∷-⊆ mU (∷-⊆ (sub-Uˡ P mU) (∷-⊆ (sub-Uʳ P mU) (λ _ ())))) e
           (hf (∈-++⁺ʳ (map (nextFact v) nexts) _
                  (∈-++⁺ʳ (map (boxFact v) (demandedBoxes v)) _
                     (∈-map⁺ (untilFact v) m)))) })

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
    meetsStep v skelRow
      (all-intro (holdsIn skelRow) (demands v) λ X m -> trans (demandReads X m) (h m))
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
-- Covering: every member of Ys is in Xs or in Zs.  A reading that makes
-- beta Ys true and beta Xs false then makes beta Zs true, since the true
-- disjunct of beta Ys is a disjunct of one of the two.

Covers : List Val -> List Val -> List Val -> Set
Covers Ys Xs Zs = ∀[ y ∈ Ys ] (y ∈ Xs ⊎ y ∈ Zs)

coverRead : (ρ : Formula -> Bool) (Ys Xs Zs : List Val) -> Covers Ys Xs Zs
         -> evalSkel ρ (beta Ys) ≡ true -> evalSkel ρ (beta Xs) ≡ false
         -> evalSkel ρ (beta Zs) ≡ true
coverRead ρ Ys Xs Zs cov eY eX =
  [ (λ e -> emptyElim (true≢false (trans (sym e) eX))) , (λ e -> e) ]
    (∨ᵇ-true _ _ (⋁ElimTrue ρ (map chi Ys) (beta Xs ∨ beta Zs) each eY))
  where
    each : ∀ⁱ[ D ∈ map chi Ys ] evalSkel ρ (D ⇒ beta Xs ∨ beta Zs) ≡ true
    each m with ∈-map⁻ chi Ys m
    ... | y , my , refl =
      ⇒ᵇ-intro (evalSkel ρ (chi y)) _ λ e ->
        [ (λ mx -> ∨ᵇ-introˡ _ _ (⋁True ρ (map chi Xs) (∈-map⁺ chi mx) e))
        , (λ mz -> ∨ᵇ-introʳ _ _ (⋁True ρ (map chi Zs) (∈-map⁺ chi mz) e)) ]
          (cov y my)

-- The two tautologies a covering gives: stepping, where the successors Ys
-- of a state lie in the refuted Xs or in Zs, and joining, where the
-- refutations of Xs and Zs refute Ys.

-- Without a refuted list: a list inside Zs implies Zs.
tautInto : (Ys Zs : List Val) -> Ys ⊆ Zs -> Tautology (beta Ys ⇒ beta Zs)
tautInto Ys Zs sub ρ =
  ⇒ᵇ-intro _ _ λ eY -> coverRead ρ Ys [] Zs (λ y m -> inr (sub y m)) eY refl

tautSucc : (Ys Xs Zs : List Val) -> Covers Ys Xs Zs
        -> Tautology (beta Ys ⇒ ¬ beta Xs ⇒ beta Zs)
tautSucc Ys Xs Zs cov ρ =
  ⇒ᵇ-intro _ _ λ eY -> ⇒ᵇ-intro _ _ λ eX ->
    coverRead ρ Ys Xs Zs cov eY (¬ᵇ-true _ eX)

tautJoin : (Ys Xs Zs : List Val) -> Covers Ys Xs Zs
        -> Tautology (¬ beta Xs ⇒ ¬ beta Zs ⇒ ¬ beta Ys)
tautJoin Ys Xs Zs cov ρ =
  ⇒ᵇ-intro _ _ λ eX -> ⇒ᵇ-intro _ _ λ eZ ->
    cong ¬ᵇ_ (refuteTrue _ λ eY ->
      true≢false (trans (sym (coverRead ρ Ys Xs Zs cov eY (¬ᵇ-true _ eX)))
                        (¬ᵇ-true _ eZ)))

------------------------------------------------------------------------
-- The closing tautology: given a list Xs holding Ust, the state condition
-- and the refutation of beta Xs imply ¬ P.  A reading making P true gives
-- a state containing P, which lies in Ust (ustSeed), so in Xs, whose beta
-- it makes true.

closeFormula : List Val -> Formula
closeFormula Xs = stateCondition ⇒ ¬ beta Xs ⇒ ¬ P

tautClose : (Xs : List Val) -> (∀[ z ∈ Ust ] z ∈ Xs)
         -> Tautology (closeFormula Xs)
tautClose Xs cover ρ =
  assumingState ρ (¬ beta Xs ⇒ ¬ P) λ rs ->
  ⇒ᵇ-intro _ _ λ eX ->
  cong ¬ᵇ_ (refuteTrue (evalSkel ρ P) λ eP ->
    true≢false
      (trans (sym (⋁True ρ (map chi Xs)
                     (∈-map⁺ chi (cover (skelRow ρ)
                                        (ustSeed (skelRow∈allStates ρ rs)
                                                 (trans (reads ρ P (sub-self P)) eP))))
                     (chiTrue ρ)))
             (¬ᵇ-true _ eX)))

------------------------------------------------------------------------
-- Projecting chi, as one node.  chi v has a literal per atom only, but
-- chi v ⇒ lit A (holdsIn v A) is a skeleton tautology for every A in sub P,
-- atom or not: a reading that makes chi v true reads A as v does (chiReads).

tautProj : (v : Val) -> ∀ⁱ[ A ∈ sub P ] Tautology ((chi v) ⇒ (litOf v A))
tautProj v {A} m ρ =
  ⇒ᵇ-intro (evalSkel ρ (chi v)) (evalSkel ρ (litOf v A)) (λ e -> litOfTrue ρ v e A m)

------------------------------------------------------------------------
-- The step lemma as one pc node.  Its premises are the facts of v, the
-- (K○) instances that carry the successor chain under ○ (kSteps), and that
-- chain under ○; with chi v they give beta of the successors next.  Read
-- true, chi v and the facts give every demand next (demandsNext), and the
-- (K○) instances peel the demands off the chain (kStepsRead).

stepPremises : Val -> List Formula
stepPremises v = facts v ++ kSteps (demands v) (beta (outs allStates v))
              ++ (○ (⇒List (demands v) (beta (outs allStates v))) ∷ [])

tautFacts : (v : Val)
         -> Tautology (⇒List (stepPremises v) (chi v ⇒ ○ beta (outs allStates v)))
tautFacts v ρ =
  ⇒Chain ρ (stepPremises v) _ λ h ->
  ⇒ᵇ-intro _ _ λ e ->
    kStepsRead ρ (demands v) β
      (λ m -> h (∈-++⁺ʳ (facts v) _ (∈-++⁺ˡ (kSteps (demands v) β) _ m)))
      (h (∈-++⁺ʳ (facts v) _ (∈-++⁺ʳ (kSteps (demands v) β) _ here)))
      (demandsNext ρ v e (λ m -> h (∈-++⁺ˡ (facts v) _ m)))
  where
    β : Formula
    β = beta (outs allStates v)
