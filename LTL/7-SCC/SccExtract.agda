{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.7-SCC.SccExtract -- a certificate refutes every state of Ust.
--
--     ustCertRefuted : Cert evPreds Ust -> ∀[ z ∈ Ust ] ⊢ ¬ (chi z)
--
-- The graph search's NEGATIVE answer is a Cert: the order in which it removed
-- the vertices, each a sink or a block (a closed component missing some
-- fairness set).  certAll turns it into an induction whose hypothesis,
-- Refuted ws, says that every state of Ust outside ws is refuted:
--
--   sink   (R1): x has no successor inside ws.  extractR1 refutes x by the
--          step lemma, every successor lying outside ws.
--   block  the component C misses  evPred A , i.e. at every state of C the
--          eventuality ¬ □ A is pending and A holds.  extractBlock refutes the
--          whole of C with one use of (Ind), the invariant being beta of C.
--
-- The hypothesis ranges over Ust, not allStates: the step lemma offers ALL
-- state-successors, and ustClosed puts those of a member of Ust back in Ust,
-- where the hypothesis applies.  certAll knows nothing of Ust, so a block is
-- intersected with Ust on the spot (D below).  provableSCC
-- (LTL.8-Procedures.Decide) turns the refutations into a derivation of Q at
-- P = ¬ Q.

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
open import LTL.6-Countermodel.Lasso P using (evPred; evPreds; ∈-evPreds⁻)

------------------------------------------------------------------------
-- The induction hypothesis: refutability, relativised to Ust because
-- HoldsOutside covers every valuation outside ws.

UstRef : Val -> Set
UstRef u = u ∈ Ust -> ⊢ ¬ (chi u)

Refuted : Subgraph -> Set
Refuted ws = HoldsOutside UstRef ws

-- The base of the induction: nothing of Ust is outside Ust.

ustRefuted : Refuted Ust
ustRefuted u e mu = emptyElim (∈ᵛ-false Ust u e mu)

------------------------------------------------------------------------
-- The sink case, (R1).  stepLemma gives the successors of u inside
-- allStates; one inside ws would be an out-neighbour of u in ws, and u is a
-- sink there.  So every disjunct of beta is refuted by the hypothesis, (D1)
-- puts the refutation under ○, and (Lin) brings the negation out.

¬Beta : (ws : List Val)
     -> (∀[ w ∈ ws ] ⊢ ¬ (chi w))
     -> ⊢ ¬ (beta ws)
¬Beta ws h =
  refute {beta ws} {⊤}
         (liftP deriv⊤)
         (betaElimPC ws (λ w m -> mp ¬Elim (h w m)))

extractR1 : (ws : Subgraph) (u : Val) -> Sink ws u -> Refuted ws -> UstRef u
extractR1 ws u isSink ih mu =
  refute (stepLemma u)
         (liftP (mp linFwd (○Gen (¬Beta (outs allStates u) each))))
  where
    outside : ∀[ w ∈ outs allStates u ] w ∈ᵛ ws ≡ false
    outside w m = ∉ᵛ-intro ws w λ mw ->
      null-∈ (outs ws u) isSink (∈-outs⁺ ws u mw (snd (∈-outs⁻ allStates u m)))

    each : ∀[ w ∈ outs allStates u ] ⊢ ¬ (chi w)
    each w m = ih w (outside w m)
                    (ustClosed mu (fst (∈-outs⁻ allStates u m))
                                  (snd (∈-outs⁻ allStates u m)))

------------------------------------------------------------------------
-- The block case: a component C, closed inside ws, with □ A pending and A
-- holding at every state, is refuted by (Ind) with the invariant B = beta C:
-- (i) B ⇒ A by (L2) and (L5); (ii) B ⇒ ○ B by the step lemma, dropping the
-- successors outside ws by the induction hypothesis and keeping the rest by
-- closure; (iii) B ⇒ □ A by (Ind).

extractBlock : (ws : Subgraph) (C : List Val) (u : Val)
            -> u ∈ Ust -> Refuted ws
            -> (A : Formula) -> □ A ∈ sub P
            -> C ⊆ Ust
            -> Closed[ step ▷ allStates ∩ˡ ws ] C
            -> (∀[ z ∈ C ] holdsIn z A ≡ true)
            -> holdsIn u (□ A) ≡ false -> u ∈ C
            -> ⊢ ¬ (chi u)
extractBlock ws C u mu ih A mbox cUst cCl cHold pend mc = refute chi□ chi¬□
  where
    -- (i)
    betaA : ⊢ (beta C) ⇒ A
    betaA = betaElimPC C eachA
      where
        eachA : ∀[ w ∈ C ] ⊢ (chi w) ⇒ A
        eachA w m = subst (λ b -> ⊢ (chi w) ⇒ (lit A b)) (cHold w m)
                          (chiProj w (sub-□ P mbox))

    -- (ii)
    intoC : ∀[ w ∈ C ] ⊢ (beta (outs allStates w)) ⇒ (beta C)
    intoC w m = betaElimPC (outs allStates w) eachS
      where
        eachS : ∀[ w' ∈ outs allStates w ] ⊢ (chi w') ⇒ (beta C)
        eachS w' m' = by∈ᵛ
          where
            pr : w' ∈ allStates × step w w' ≡ true
            pr = ∈-outs⁻ allStates w m'

            by∈ᵛ : ⊢ (chi w') ⇒ (beta C)
            by∈ᵛ with w' ∈ᵛ ws in eb
            ... | false =
              mp ¬Elim (ih w' eb (ustClosed (cUst w m) (fst pr) (snd pr)))
            ... | true  =
              betaIntro C (cCl m (∈-∩ˡ⁺ ws (fst pr) (∈ᵛ-sound ws w' eb)) (snd pr))

    betaNext : ⊢ (beta C) ⇒ ○ (beta C)
    betaNext = betaElimPC C eachN
      where
        eachN : ∀[ w ∈ C ] ⊢ (chi w) ⇒ ○ (beta C)
        eachN w m = ⇒Trans (stepLemma w) (○Mono (intoC w m))

    -- (iii)
    chi□ : ⊢ (chi u) ⇒ □ A
    chi□ = ⇒Trans (betaIntro C mc) (⇒Trans (indRule betaNext) (□Mono betaA))

    chi¬□ : ⊢ (chi u) ⇒ ¬ □ A
    chi¬□ = subst (λ b -> ⊢ (chi u) ⇒ (lit (□ A) b)) pend
                        (chiProj u mbox)

------------------------------------------------------------------------
-- certAll's block hypothesis, at R = UstRef, so that its hypothesis
-- HoldsOutside UstRef ws is Refuted ws; extractR1 is its sink hypothesis as
-- it stands.  The fairness set is read back as an eventuality
-- (∈-evPreds⁻), its falsity on C gives the two hypotheses, and the
-- component is intersected with Ust P.

blockStep : (ws : Subgraph) (C : List Val) (f : Subset Val) -> f ∈ evPreds
         -> Closed[ step ▷ ws ] C -> None f C
         -> Refuted ws -> ∀[ z ∈ C ] UstRef z
blockStep ws C f mf cl mis ih z mz mzU = isEvPred (∈-evPreds⁻ mf)
  where
    isEvPred : (∃[ A ∈ boxes ] f ≡ evPred A)
       -> ⊢ ¬ (chi z)
    isEvPred (A , mA , ef) =
      extractBlock ws D z mzU ih A (boxSub mA)
                   (∩ˡ-snd C Ust) dCl dHold pend (∈-∩ˡ⁺ Ust mz mzU)
      where
        missA : ∀[ y ∈ C ] y ∉ˢ evPred A
        missA y my = subst (λ h -> y ∉ˢ h) ef (mis y my)

        -- the component, cut down to the states chi is stated for
        D : List Val
        D = C ∩ˡ Ust

        -- still closed: C's closure puts the successor in C, ustClosed puts
        -- it in Ust P, and D is the intersection
        dCl : Closed[ step ▷ allStates ∩ˡ ws ] D
        dCl my my' st =
          ∈-∩ˡ⁺ Ust (cl (∩ˡ-fst C Ust _ my) (∩ˡ-snd allStates ws _ my') st)
                    (ustClosed (∩ˡ-snd C Ust _ my) (∩ˡ-fst allStates ws _ my') st)

        dHold : ∀[ y ∈ D ] holdsIn y A ≡ true
        dHold y my =
          ¬ᵇ-false (holdsIn y A)
                   (∨ᵇ-falseʳ (holdsIn y (□ A)) (¬ᵇ holdsIn y A)
                              (missA y (∩ˡ-fst C Ust y my)))

        pend : holdsIn z (□ A) ≡ false
        pend = ∨ᵇ-falseˡ (holdsIn z (□ A)) (¬ᵇ holdsIn z A) (missA z mz)

------------------------------------------------------------------------
-- A certificate for Ust refutes all of it.  The induction starts from
-- ustRefuted.

ustCertRefuted : Cert evPreds Ust
              -> ∀[ z ∈ Ust ] ⊢ ¬ (chi z)
ustCertRefuted c = certAll evPreds UstRef extractR1 blockStep c ustRefuted

------------------------------------------------------------------------
-- The search, run on the whole state set.  fairOrCert rather than fairGraph:
-- fairGraph certifies only the states reachable from one vertex, while the
-- refutation has to cover every state of Ust P.

sccGraph : FairIn Ust evPreds ⊎
           Cert evPreds Ust
sccGraph =
  fairOrCert evPreds Ust (∈ᵛ-complete Ust) (listFinite Ust)
