{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.7-SCC.SccExtract -- a certificate refutes P.
--
--     certRefutesP : Cert evPreds Ust -> ⊢ ¬ P
--
-- The graph search's NEGATIVE answer is a Cert: the order in which it removed
-- the vertices, each a sink or a block (a closed component missing some
-- fairness set).  certBlocks turns it into an induction whose hypothesis,
-- Refuted ws, says that every state of Ust outside ws is refuted, and
-- whose answer is each removed component with a refutation of its beta:
--
--   sink   (R1): x has no successor inside ws.  extractR1 refutes x by the
--          step lemma, every successor lying outside ws.
--   block  the component C misses  evPred A , i.e. at every state of C the
--          eventuality ¬ □ A is pending and A holds.  extractBlock refutes
--          beta of all of C with one use of (Ind), the invariant being beta
--          of C.
--
-- closePC (LTL.5-States.CompletePC) then refutes P with one pc node, the
-- blocks covering Ust.  Each block is refuted once, as a whole, so the
-- derivation holds one copy of each invariant.  The hypothesis ranges over
-- Ust, not allStates: the step lemma offers ALL state-successors, and
-- ustClosed puts those of a member of Ust back in Ust, where the hypothesis
-- applies.  certBlocks knows nothing of Ust, so a block is intersected with
-- Ust on the spot (D below).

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

------------------------------------------------------------------------
-- The induction hypothesis: refutability, relativised to Ust because
-- HoldsOutside covers every valuation outside ws.  A block is refuted as a
-- whole, through its part in Ust, and that refutes each of its states
-- (fromBlock).

UstRef : Val -> Set
UstRef u = u ∈ Ust -> ⊢ ¬ (chi u)

Refuted : Subgraph -> Set
Refuted ws = HoldsOutside UstRef ws

BlockRef : List Val -> Set
BlockRef C = ⊢ ¬ (beta (C ∩ˡ Ust))

fromBlock : (C : List Val) -> BlockRef C -> ∀[ z ∈ C ] UstRef z
fromBlock C r z mz mzU = modusTollens (betaIntro (C ∩ˡ Ust) (∈-∩ˡ⁺ Ust mz mzU)) r

-- The base of the induction: nothing of Ust is outside Ust.

ustRefuted : Refuted Ust
ustRefuted u e mu = emptyElim (∈ᵛ-false Ust u e mu)

------------------------------------------------------------------------
-- The sink case, (R1).  stepLemma gives the successors of u inside
-- allStates; one inside ws would be an out-neighbour of u in ws, and u is a
-- sink there.  So every disjunct of beta is refuted by the hypothesis, (D1)
-- puts the refutation under ○, and (Lin) brings the negation out.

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

-- certBlocks's sink hypothesis: the block [ x ].

sinkBlock : (ws : Subgraph) (x : Val) -> Sink ws x -> Refuted ws
         -> BlockRef (x ∷ [])
sinkBlock ws x isSink ih = ¬Beta ((x ∷ []) ∩ˡ Ust) each
  where
    each : ∀[ w ∈ (x ∷ []) ∩ˡ Ust ] ⊢ ¬ (chi w)
    each w m with ∩ˡ-fst (x ∷ []) Ust w m
    ... | here     = extractR1 ws x isSink ih (∩ˡ-snd (x ∷ []) Ust w m)
    ... | there ()

------------------------------------------------------------------------
-- The block case: a list D, closed inside ws, where at every state A holds
-- and the eventuality ¬ □ A is pending, is refuted by (Ind) with the
-- invariant B = beta D:
-- (i) B ⇒ A by (L5); (ii) B ⇒ ○ B by the step lemma, dropping the
-- successors outside ws by the induction hypothesis and keeping the rest by
-- closure; (iii) B ⇒ □ A by (Ind), while B ⇒ ¬ □ A by (L5).

extractBlock : (ws : Subgraph) (D : List Val) -> Refuted ws
            -> (A : Formula) -> □ A ∈ sub P
            -> D ⊆ Ust
            -> Closed[ step ▷ allStates ∩ˡ ws ] D
            -> (∀[ z ∈ D ] holdsIn z A ≡ true)
            -> (∀[ z ∈ D ] Pending z A)
            -> ⊢ ¬ (beta D)
extractBlock ws D ih A mbox dUst dCl dHold dPend = refute beta□ beta¬□
  where
    -- (i)
    betaA : ⊢ (beta D) ⇒ A
    betaA = betaElimPC D eachA
      where
        eachA : ∀[ w ∈ D ] ⊢ (chi w) ⇒ A
        eachA w m = subst (λ b -> ⊢ (chi w) ⇒ (lit A b)) (dHold w m)
                          (chiProj w (sub-□ P mbox))

    -- (ii)
    intoD : ∀[ w ∈ D ] ⊢ (beta (outs allStates w)) ⇒ (beta D)
    intoD w m = betaElimPC (outs allStates w) eachS
      where
        eachS : ∀[ w' ∈ outs allStates w ] ⊢ (chi w') ⇒ (beta D)
        eachS w' m' = by∈ᵛ
          where
            pr : w' ∈ allStates × step w w' ≡ true
            pr = ∈-outs⁻ allStates w m'

            by∈ᵛ : ⊢ (chi w') ⇒ (beta D)
            by∈ᵛ with w' ∈ᵛ ws in eb
            ... | false =
              mp ¬Elim (ih w' eb (ustClosed (dUst w m) (fst pr) (snd pr)))
            ... | true  =
              betaIntro D (dCl m (∈-∩ˡ⁺ ws (fst pr) (∈ᵛ-sound ws w' eb)) (snd pr))

    betaNext : ⊢ (beta D) ⇒ ○ (beta D)
    betaNext = betaElimPC D eachN
      where
        eachN : ∀[ w ∈ D ] ⊢ (chi w) ⇒ ○ (beta D)
        eachN w m = ⇒Trans (stepLemma w) (○Mono (intoD w m))

    -- (iii)
    beta□ : ⊢ (beta D) ⇒ □ A
    beta□ = ⇒Trans (indRule betaNext) (□Mono betaA)

    beta¬□ : ⊢ (beta D) ⇒ ¬ □ A
    beta¬□ = betaElimPC D each¬□
      where
        each¬□ : ∀[ u ∈ D ] ⊢ (chi u) ⇒ ¬ □ A
        each¬□ u m = subst (λ b -> ⊢ (chi u) ⇒ (lit (□ A) b)) (dPend u m)
                           (chiProj u mbox)

------------------------------------------------------------------------
-- certBlocks's block hypothesis, at R = UstRef, so that its hypothesis
-- HoldsOutside UstRef ws is Refuted ws.  The fairness set is read back as
-- an eventuality (∈-evPreds⁻), missing it on C gives the two hypotheses
-- (evMiss), and the component is intersected with Ust.

blockStep : (ws : Subgraph) (C : List Val) (f : Subset Val) -> f ∈ evPreds
         -> Closed[ step ▷ ws ] C -> None f C
         -> Refuted ws -> BlockRef C
blockStep ws C f mf cl mis ih = isEvPred (∈-evPreds⁻ mf)
  where
    isEvPred : (∃[ A ∈ boxes ] f ≡ evPred A) -> BlockRef C
    isEvPred (A , mA , ef) =
      extractBlock ws D ih A (boxSub mA) (∩ˡ-snd C Ust) dCl dHold dPend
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
        dHold y my = snd (evMiss A y (missA y (∩ˡ-fst C Ust y my)))

        dPend : ∀[ y ∈ D ] Pending y A
        dPend y my = fst (evMiss A y (missA y (∩ˡ-fst C Ust y my)))

------------------------------------------------------------------------
-- A certificate for Ust refutes P: certBlocks, from ustRefuted, gives the
-- removed blocks refuted and covering Ust, and closePC concludes.

certRefutesP : Cert evPreds Ust -> ⊢ ¬ P
certRefutesP c = closePC (fst blocks) (snd blocks)
  where
    blocks : Σ[ bs ∈ List RefutedBlock ] (∀[ z ∈ Ust ] ∃[ b ∈ bs ] z ∈ fst b)
    blocks = certBlocks evPreds UstRef BlockRef fromBlock sinkBlock blockStep
                        c ustRefuted

------------------------------------------------------------------------
-- The search, run on the whole state set.  fairOrCert rather than fairGraph:
-- fairGraph certifies only the states reachable from one vertex, while the
-- refutation has to cover every state of Ust P.

sccGraph : FairIn evPreds Ust ⊎
           Cert evPreds Ust
sccGraph =
  fairOrCert evPreds Ust (∈ᵛ-complete Ust) (listFinite Ust)
