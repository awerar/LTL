{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.7-SCC.SccExtract -- a certificate refutes P.
--
--     certRefutesP : Cert evPreds Ust -> ⊢ ¬ P
--
-- The graph search's NEGATIVE answer is a Cert: the order in which it removed
-- the vertices, each a sink or a block (a closed component missing some
-- fairness set).  certFold walks it carrying Removed ws: the states of Ust
-- outside ws, listed as done, with ONE derivation of  □ ¬ beta done.  Each
-- removal refutes the component under that hypothesis and adds it to done:
--
--   sink   (R1): every successor of x lies in done, so chi x implies
--          ○ beta [], that is ○ ⊥, where ¬ beta done holds next.
--   block  the component C misses  evPred e , i.e. at every state of C the
--          eventuality e is pending and not fulfilled: ¬ □ A with A holding,
--          or A U B with B failing.  Both say  ¬ □ X  for a formula X that
--          holds throughout (X = A, resp. X = ¬ B by (UEv)), and one use of
--          (Ind), with invariant beta C and the hypothesis boxed, gives □ X.
--
-- The hypothesis is boxed so that it holds at the next instant and under
-- (Ind).  Each derivation of it is used once, by the next removal, so the
-- derivation grows linearly with the certificate, with one copy of each
-- invariant.  At the end done holds Ust, and closePC
-- (LTL.5-States.CompletePC) refutes P.

open import LTL.2-Syntax.Formula using (Formula)

module LTL.7-SCC.SccExtract (P : Formula) where

open import LTL.5-States.Common
open import LTL.5-States.Valuation P
open import LTL.5-States.State P
open import LTL.5-States.Step P
open import LTL.5-States.StateGraph P
open import LTL.5-States.StepLemma P
open import LTL.5-States.CompletePC P
open import LTL.5-States.Closure P
open import LTL.5-States.Eventuality P
open import LTL.5-States.Taut P using (Covers; tautSucc; tautJoin)

------------------------------------------------------------------------
-- What is known while ws is left: ws lies in Ust, and the states of Ust
-- outside ws are listed in done, which is refuted at every instant.

record Removed (ws : Subgraph) : Set where
  constructor removedAs
  field
    inUst   : ws ⊆ Ust
    done    : List Val
    covered : HoldsOutside (λ z -> z ∈ Ust -> z ∈ done) ws
    refuted : ⊢ □ ¬ beta done

-- At the start nothing is removed: beta [] is ⊥.

noneRemoved : Removed Ust
noneRemoved =
  removedAs (λ z m -> m) [] (λ z e mz -> emptyElim (∈ᵛ-false Ust z e mz)) (gen ¬⊥)

module _ (ws : Subgraph) (s : Removed ws) where

  open Removed s

  ----------------------------------------------------------------------
  -- One step.  A successor of a state of ws lies in Ust (ustClosed).  A
  -- state whose successors lie in done or Zs steps into Zs where ¬ beta done
  -- holds next: the step lemma, then the covering as one tautology.  The
  -- hypothesis is discharged once per removal (stepUnder, indUnder).

  succInUst : ∀ⁱ[ w ∈ ws ] ∀ⁱ[ w' ∈ outs allStates w ] w' ∈ Ust
  succInUst mw m =
    ustClosed (inUst _ mw) (fst (∈-outs⁻ allStates _ m)) (snd (∈-outs⁻ allStates _ m))

  stepInto : (w : Val) (Zs : List Val) -> Covers (outs allStates w) done Zs
          -> ⊢ chi w ⇒ ○ (¬ beta done ⇒ beta Zs)
  stepInto w Zs cov =
    ⇒Trans (stepLemma w) (○Mono (pc (tautSucc (outs allStates w) done Zs cov)))

  ----------------------------------------------------------------------
  -- Removing C, refuted under the hypothesis through Zs, a list holding
  -- C's states in Ust: done grows to Zs ++ done, refuted by discharging the
  -- hypothesis against the one derivation carried, and boxed again (gen).

  removeBy : (C Zs : List Val) -> (∀[ z ∈ C ] (z ∈ Ust -> z ∈ Zs))
          -> ⊢ □ ¬ beta done ⇒ ¬ beta Zs -> Removed (ws ∖ C)
  removeBy C Zs inZs r =
    removedAs (λ z m -> inUst z (∖-⊆ ws C z m)) (Zs ++ done) cov
              (gen (mp joined refuted))
    where
      joined : ⊢ □ ¬ beta done ⇒ ¬ beta (Zs ++ done)
      joined =
        combine □Elim r
          (pc (tautJoin (Zs ++ done) done Zs
                        (λ y m -> [ inr , inl ] (∈-++⁻ Zs done m))))

      cov : HoldsOutside (λ z -> z ∈ Ust -> z ∈ Zs ++ done) (ws ∖ C)
      cov z e mz with z ∈ᵛ C in ec
      ... | true  = ∈-++⁺ˡ Zs done (inZs z (∈ᵛ-sound C z ec) mz)
      ... | false =
        ∈-++⁺ʳ Zs done
          (covered z (∉ᵛ-intro ws z λ mw -> ∈ᵛ-false (ws ∖ C) z e (∈-∖⁺ C mw ec))
                   mz)

  ----------------------------------------------------------------------
  -- The sink case, (R1): x has no successor in ws, so all of them are in
  -- done, and chi x implies ○ beta [], that is ○ ⊥.

  sinkStep : (C : List Val) (x : Val) -> x ∈ ws -> Sink ws x
          -> (∀[ y ∈ C ] y ≡ x) -> Removed (ws ∖ C)
  sinkStep C x mx isSink same =
    removeBy C (x ∷ []) (λ z mz _ -> subst (λ y -> y ∈ x ∷ []) (sym (same z mz)) here)
             (refuteUnder (stepUnder (stepInto x [] gone)) ¬○⊥)
    where
      gone : Covers (outs allStates x) done []
      gone w' m =
        inl (covered w'
                     (∉ᵛ-intro ws w' λ mw ->
                        null-∈ (outs ws x) isSink
                               (∈-outs⁺ ws x mw (snd (∈-outs⁻ allStates x m))))
                     (succInUst mx m))

  ----------------------------------------------------------------------
  -- The block case: C inside ws and closed there, where every state
  -- implies X and ¬ □ X.  Under the hypothesis beta C steps into itself
  -- (a successor outside ws is in done), so (Ind) gives beta C ⇒ □ beta C,
  -- hence □ X by (L5), against ¬ □ X by (L5).

  blockRef : (C : List Val) -> C ⊆ ws -> Closed[ step ▷ ws ] C -> (X : Formula)
          -> (∀[ z ∈ C ] ⊢ (chi z) ⇒ X)
          -> (∀[ z ∈ C ] ⊢ (chi z) ⇒ ¬ □ X)
          -> ⊢ □ ¬ beta done ⇒ ¬ beta C
  blockRef C cIn cl X eachX each¬□ =
    contradictUnder (indUnder (betaElimPC C next))
                    (□Mono (betaElimPC C eachX))
                    (betaElimPC C each¬□)
    where
      next : ∀[ w ∈ C ] ⊢ chi w ⇒ ○ (¬ beta done ⇒ beta C)
      next w m = stepInto w C cov
        where
          cov : Covers (outs allStates w) done C
          cov w' m' with w' ∈ᵛ ws in eb
          ... | true  = inr (cl m (∈ᵛ-sound ws w' eb) (snd (∈-outs⁻ allStates w m')))
          ... | false = inl (covered w' eb (succInUst (cIn w m) m'))

  -- certFold's block step.  The fairness set is read back as an
  -- eventuality (∈-evPreds⁻), and missing it on C gives the two hypotheses
  -- (evMiss).  Each is a bit of the state, so chiLit turns it into an
  -- implication from chi:
  --
  --   ¬ □ A   pending:  chi ⇒ ¬ □ A;   A holding:  chi ⇒ A          (X = A)
  --   A U B   pending:  chi ⇒ A U B, so chi ⇒ ¬ □ ¬ B by (UEv);
  --           B failing:  chi ⇒ ¬ B                               (X = ¬ B)

  blockStep : (C : List Val) (f : Subset Val) -> f ∈ evPreds -> C ⊆ ws
           -> Closed[ step ▷ ws ] C -> None f C -> Removed (ws ∖ C)
  blockStep C f mf cIn cl mis =
    removeBy C C (λ z mz _ -> mz) (isEvPred (∈-evPreds⁻ mf))
    where
      byKind : (e : Eventuality) -> Indexed e
            -> (∀[ y ∈ C ] pending e y ≡ true) -> (∀[ y ∈ C ] fulfilled e y ≡ false)
            -> ⊢ □ ¬ beta done ⇒ ¬ beta C
      byKind (ev□ A) mA dPend dHold =
        blockRef C cIn cl A
          (λ y my -> chiLit y (sub-□ P (boxSub mA)) (¬ᵇ-false (holdsIn y A) (dHold y my)))
          (λ y my -> chiLit y (boxSub mA) (¬ᵇ-true (holdsIn y (□ A)) (dPend y my)))
      byKind (evU A B) mU dPend dFail =
        blockRef C cIn cl (¬ B)
          (λ y my -> chiLit y (sub-Uʳ P (untilSub mU)) (dFail y my))
          (λ y my -> ⇒Trans (chiLit y (untilSub mU) (dPend y my)) uev)

      isEvPred : (∃[ e ∈ eventualities ] f ≡ evPred e) -> ⊢ □ ¬ beta done ⇒ ¬ beta C
      isEvPred (e , me , ef) =
        byKind e (∈-eventualities⁻ me)
          (λ y my -> fst (evMiss e y (missE y my)))
          (λ y my -> snd (evMiss e y (missE y my)))
        where
          missE : ∀[ y ∈ C ] y ∉ˢ evPred e
          missE y my = subst (λ h -> y ∉ˢ h) ef (mis y my)

------------------------------------------------------------------------
-- A certificate for Ust refutes P: certFold carries Removed from
-- noneRemoved to the empty subgraph, where done holds all of Ust, and
-- closePC concludes.

certRefutesP : Cert evPreds Ust -> ⊢ ¬ P
certRefutesP c = closePC done (λ z mz -> covered z refl mz) (mp □Elim refuted)
  where
    open Removed
      (certFold evPreds Removed
                (λ ws C x mx e same s -> sinkStep ws s C x mx e same)
                (λ ws C f mf cIn cl mis s -> blockStep ws s C f mf cIn cl mis)
                c noneRemoved)

------------------------------------------------------------------------
-- The search, run on the whole state set rather than on what one vertex
-- reaches, because the refutation has to cover every state of Ust.

sccGraph : FairIn evPreds Ust ⊎ Cert evPreds Ust
sccGraph =
  fairOrCert evPreds Ust (∈ᵛ-complete Ust) (listFinite Ust)
