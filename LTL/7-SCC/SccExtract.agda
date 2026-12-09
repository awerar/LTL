{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.7-SCC.SccExtract -- a certificate refutes P, and so proves any C
-- that ¬ P implies:
--
--     certRefutesP : (C : Formula) -> Tautology (¬ P ⇒ C) -> Cert evPreds Ust -> ⊢ C
--
-- The graph search's NEGATIVE answer is a Cert: the order in which it removed
-- the vertices, each a sink or a block (a closed component missing some
-- fairness set).  certFold walks it carrying Removed ws: the states of Ust
-- outside ws, listed as done, with ONE derivation of  □ ¬ beta done.  A
-- removal whose states step only among themselves, in the whole state
-- graph, is refuted outright, as the first one (Fresh) always is; any other
-- is refuted under that hypothesis.  Either way it joins done:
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
open import LTL.5-States.Taut P using (Covers; tautSucc; tautJoin; tautInto)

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

-- Before the first removal: ws lies in Ust and holds all of it.

record Fresh (ws : Subgraph) : Set where
  constructor freshAs
  field
    inUst : ws ⊆ Ust
    full  : HoldsOutside (λ z -> z ∈ Ust -> Empty) ws

------------------------------------------------------------------------
-- What a block's missed fairness set says.  It is read back as an
-- eventuality (∈-evPreds⁻), and missing it on C gives two hypotheses
-- (evMiss).  Each is a bit of the state, so chiLit turns it into an
-- implication from chi:
--
--   ¬ □ A   pending:  chi ⇒ ¬ □ A;   A holding:  chi ⇒ A          (X = A)
--   A U B   pending:  chi ⇒ A U B, so chi ⇒ ¬ □ ¬ B by (UEv);
--           B failing:  chi ⇒ ¬ B                               (X = ¬ B)

record Missed (C : List Val) : Set where
  constructor missedAs
  field
    promise : Eventuality       -- the eventuality never fulfilled on C
    X       : Formula
    eachX   : ∀[ z ∈ C ] ⊢ (chi z) ⇒ X
    each¬□  : ∀[ z ∈ C ] ⊢ (chi z) ⇒ ¬ □ X

missed : (C : List Val) (f : Subset Val) -> f ∈ evPreds -> None f C -> Missed C
missed C f mf mis = isEvPred (∈-evPreds⁻ mf)
  where
    byKind : (e : Eventuality) -> Indexed e
          -> (∀[ y ∈ C ] pending e y ≡ true) -> (∀[ y ∈ C ] fulfilled e y ≡ false)
          -> Missed C
    byKind (ev□ A) mA dPend dHold =
      missedAs (ev□ A) A
        (λ y my -> chiLit y (sub-□ P (boxSub mA)) (¬ᵇ-false (holdsIn y A) (dHold y my)))
        (λ y my -> chiLit y (boxSub mA) (¬ᵇ-true (holdsIn y (□ A)) (dPend y my)))
    byKind (evU A B) mU dPend dFail =
      missedAs (evU A B) (¬ B)
        (λ y my -> chiLit y (sub-Uʳ P (untilSub mU)) (dFail y my))
        (λ y my -> ⇒Trans (chiLit y (untilSub mU) (dPend y my)) uev)

    isEvPred : (∃[ e ∈ eventualities ] f ≡ evPred e) -> Missed C
    isEvPred (e , me , ef) =
      byKind e (∈-eventualities⁻ me)
        (λ y my -> fst (evMiss e y (missE y my)))
        (λ y my -> snd (evMiss e y (missE y my)))
      where
        missE : ∀[ y ∈ C ] y ∉ˢ evPred e
        missE y my = subst (λ h -> y ∉ˢ h) ef (mis y my)

------------------------------------------------------------------------
-- What one removal gives: what is known after it, and its step lemmas,
-- each the derivation its refutation uses, kept for printing.

record StepNote : Set where
  constructor stepNote
  field
    state  : Val
    target : Formula
    proof  : ⊢ (chi state) ⇒ ○ target

stepNotes : (C : List Val) (T : Formula) -> (∀[ w ∈ C ] ⊢ (chi w) ⇒ ○ T)
         -> List StepNote
stepNotes C T next = mapIn C (λ w m -> stepNote w T (next w m))

-- A derivation with its conclusion.
Proved : Set
Proved = Σ[ F ∈ Formula ] ⊢ F

record Removal (ws : Subgraph) : Set where
  constructor removedWith
  field
    after      : Removed ws
    steps      : List StepNote
    outright   : Bool     -- refuted with no hypothesis
    refutation : Proved   -- ¬ beta Zs, or  □ ¬ beta done ⇒ ¬ beta Zs

------------------------------------------------------------------------
-- Refuted outright: states whose successors, in the whole state graph, all
-- lie among them.  The step lemma aims at beta of that list directly.

stepWithin : (w : Val) (Zs : List Val) -> outs allStates w ⊆ Zs
          -> ⊢ chi w ⇒ ○ beta Zs
stepWithin w Zs sub = stepLemma w (beta Zs) (tautInto (outs allStates w) Zs sub)

-- The states of C step only into C: a test, and what it says.  The test
-- takes the state list as an argument, so that allStates is computed once
-- per test rather than once per state of C.

selfContainedIn : List Val -> List Val -> Bool
selfContainedIn as C = all (λ w -> all (λ w' -> w' ∈ᵛ C) (outs as w)) C

selfContained : List Val -> Bool
selfContained C = selfContainedIn allStates C

selfContained-sound : (C : List Val) -> selfContained C ≡ true
                   -> ∀[ w ∈ C ] outs allStates w ⊆ C
selfContained-sound C e w m w' m' =
  ∈ᵛ-sound C w'
    (all-true (λ y -> y ∈ᵛ C) (outs allStates w)
      (all-true (λ x -> all (λ y -> y ∈ᵛ C) (outs allStates x)) C e w m) w' m')

-- A sink with no successor at all: chi x implies ○ beta [], that is ○ ⊥.
sinkOutright : (x : Val) -> ⊢ chi x ⇒ ○ beta [] -> ⊢ ¬ beta (x ∷ [])
sinkOutright x toNone = modusTollens toNone ¬○⊥

-- A block that steps into itself: (Ind) gives beta C ⇒ □ beta C, hence
-- □ X by (L5), against ¬ □ X by (L5).
blockOutright : (C : List Val) -> (∀[ w ∈ C ] ⊢ chi w ⇒ ○ beta C) -> Missed C
             -> ⊢ ¬ beta C
blockOutright C next ms =
  refute (⇒Trans (indRule (betaElimPC C next)) (□Mono (betaElimPC C eachX)))
         (betaElimPC C each¬□)
  where open Missed ms

------------------------------------------------------------------------
-- The first removal, with nothing done: no hypothesis to carry.  Every
-- successor of a state of ws lies in Ust (ustClosed), hence in ws, so the
-- component steps only into itself.  done starts as its states.

module _ (ws : Subgraph) (s : Fresh ws) where

  open Fresh s

  private
    succInWs : ∀ⁱ[ w ∈ ws ] ∀ⁱ[ w' ∈ outs allStates w ] w' ∈ ws
    succInWs {w} mw {w'} m with w' ∈ᵛ ws in eb
    ... | true  = ∈ᵛ-sound ws w' eb
    ... | false =
      emptyElim (full w' eb (ustClosed (inUst w mw) (fst (∈-outs⁻ allStates w m))
                                       (snd (∈-outs⁻ allStates w m))))

    firstRemoved : (C Zs : List Val) -> (∀[ z ∈ C ] (z ∈ Ust -> z ∈ Zs))
                -> ⊢ ¬ beta Zs -> Removed (ws ∖ C)
    firstRemoved C Zs inZs r =
      removedAs (λ z m -> inUst z (∖-⊆ ws C z m)) Zs cov (gen r)
      where
        cov : HoldsOutside (λ z -> z ∈ Ust -> z ∈ Zs) (ws ∖ C)
        cov z e mz with z ∈ᵛ C in ec
        ... | true  = inZs z (∈ᵛ-sound C z ec) mz
        ... | false =
          emptyElim (full z (∉ᵛ-intro ws z λ mw -> ∈ᵛ-false (ws ∖ C) z e (∈-∖⁺ C mw ec))
                          mz)

  firstSink : (C : List Val) (x : Val) -> x ∈ ws -> Sink ws x
           -> (∀[ y ∈ C ] y ≡ x) -> Removal (ws ∖ C)
  firstSink C x mx isSink same =
    removedWith (firstRemoved C (x ∷ []) (λ z mz _ -> subst (λ y -> y ∈ x ∷ []) (sym (same z mz)) here)
                          (sinkOutright x xSteps))
            (stepNote x (beta []) xSteps ∷ []) true (_ , sinkOutright x xSteps)
    where
      none : outs allStates x ⊆ []
      none w' m =
        emptyElim (null-∈ (outs ws x) isSink
                          (∈-outs⁺ ws x (succInWs mx m) (snd (∈-outs⁻ allStates x m))))

      xSteps : ⊢ chi x ⇒ ○ beta []
      xSteps = stepWithin x [] none

  firstBlock : (C : List Val) (f : Subset Val) -> f ∈ evPreds -> C ⊆ ws
            -> Closed[ step ▷ ws ] C -> None f C -> Removal (ws ∖ C)
  firstBlock C f mf cIn cl mis =
    removedWith (firstRemoved C C (λ z mz _ -> mz) (blockOutright C next (missed C f mf mis)))
            (stepNotes C (beta C) next) true (_ , blockOutright C next (missed C f mf mis))
    where
      next : ∀[ w ∈ C ] ⊢ chi w ⇒ ○ beta C
      next w m = stepWithin w C λ w' m' ->
        cl m (succInWs (cIn w m) m') (snd (∈-outs⁻ allStates w m'))

module _ (ws : Subgraph) (s : Removed ws) where

  open Removed s

  ----------------------------------------------------------------------
  -- One step.  A successor of a state of ws lies in Ust (ustClosed).  A
  -- state whose successors lie in done or Zs steps into Zs where ¬ beta done
  -- holds next: the step lemma aimed at that covering.  The hypothesis is
  -- discharged once per removal (stepUnder, indUnder).

  succInUst : ∀ⁱ[ w ∈ ws ] ∀ⁱ[ w' ∈ outs allStates w ] w' ∈ Ust
  succInUst {w} mw m =
    ustClosed (inUst w mw) (fst (∈-outs⁻ allStates w m)) (snd (∈-outs⁻ allStates w m))

  stepInto : (w : Val) (Zs : List Val) -> Covers (outs allStates w) done Zs
          -> ⊢ chi w ⇒ ○ (¬ beta done ⇒ beta Zs)
  stepInto w Zs cov =
    stepLemma w (¬ beta done ⇒ beta Zs) (tautSucc (outs allStates w) done Zs cov)

  ----------------------------------------------------------------------
  -- Removing C through Zs, a list holding C's states in Ust: done grows to
  -- Zs ++ done, and its refutation is boxed again (gen).  A refutation of Zs
  -- under the hypothesis discharges it against the one derivation carried
  -- (removeBy); one made outright is joined to it (removeOutright).

  private
    extend : (C Zs : List Val) -> (∀[ z ∈ C ] (z ∈ Ust -> z ∈ Zs))
          -> ⊢ ¬ beta (Zs ++ done) -> Removed (ws ∖ C)
    extend C Zs inZs r =
      removedAs (λ z m -> inUst z (∖-⊆ ws C z m)) (Zs ++ done) cov (gen r)
      where
        cov : HoldsOutside (λ z -> z ∈ Ust -> z ∈ Zs ++ done) (ws ∖ C)
        cov z e mz with z ∈ᵛ C in ec
        ... | true  = ∈-++⁺ˡ Zs done (inZs z (∈ᵛ-sound C z ec) mz)
        ... | false =
          ∈-++⁺ʳ Zs done
            (covered z (∉ᵛ-intro ws z λ mw -> ∈ᵛ-false (ws ∖ C) z e (∈-∖⁺ C mw ec))
                     mz)

    joinTaut : (Zs : List Val) -> Tautology (¬ beta done ⇒ ¬ beta Zs ⇒ ¬ beta (Zs ++ done))
    joinTaut Zs =
      tautJoin (Zs ++ done) done Zs (λ y m -> [ inr , inl ] (∈-++⁻ Zs done m))

  removeBy : (C Zs : List Val) -> (∀[ z ∈ C ] (z ∈ Ust -> z ∈ Zs))
          -> ⊢ □ ¬ beta done ⇒ ¬ beta Zs -> Removed (ws ∖ C)
  removeBy C Zs inZs r =
    extend C Zs inZs (mp (combine □Elim r (pc (joinTaut Zs))) refuted)

  removeOutright : (C Zs : List Val) -> (∀[ z ∈ C ] (z ∈ Ust -> z ∈ Zs))
                -> ⊢ ¬ beta Zs -> Removed (ws ∖ C)
  removeOutright C Zs inZs r =
    extend C Zs inZs (mp (mp (pc (joinTaut Zs)) (mp □Elim refuted)) r)

  ----------------------------------------------------------------------
  -- The sink case, (R1): x has no successor in ws, so all of them are in
  -- done, and chi x implies ○ beta [], that is ○ ⊥.  With no successor at
  -- all, it is refuted outright.

  sinkStep : (C : List Val) (x : Val) -> x ∈ ws -> Sink ws x
          -> (∀[ y ∈ C ] y ≡ x) -> Removal (ws ∖ C)
  sinkStep C x mx isSink same = bySuccessors (null (outs allStates x)) refl
    where
      inX : ∀[ z ∈ C ] (z ∈ Ust -> z ∈ x ∷ [])
      inX z mz _ = subst (λ y -> y ∈ x ∷ []) (sym (same z mz)) here

      gone : Covers (outs allStates x) done []
      gone w' m =
        inl (covered w'
                     (∉ᵛ-intro ws w' λ mw ->
                        null-∈ (outs ws x) isSink
                               (∈-outs⁺ ws x mw (snd (∈-outs⁻ allStates x m))))
                     (succInUst mx m))

      bySuccessors : (b : Bool) -> null (outs allStates x) ≡ b -> Removal (ws ∖ C)
      bySuccessors true  e =
        removedWith (removeOutright C (x ∷ []) inX (sinkOutright x xSteps))
                (stepNote x (beta []) xSteps ∷ []) true (_ , sinkOutright x xSteps)
        where
          xSteps : ⊢ chi x ⇒ ○ beta []
          xSteps = stepWithin x [] λ w' m -> emptyElim (null-∈ (outs allStates x) e m)
      bySuccessors false _ =
        removedWith (removeBy C (x ∷ []) inX (refuteUnder (stepUnder xSteps) ¬○⊥))
                (stepNote x (¬ beta done ⇒ beta []) xSteps ∷ []) false
                (_ , refuteUnder (stepUnder xSteps) ¬○⊥)
        where
          xSteps : ⊢ chi x ⇒ ○ (¬ beta done ⇒ beta [])
          xSteps = stepInto x [] gone

  ----------------------------------------------------------------------
  -- The block case: C inside ws and closed there, where every state
  -- implies X and ¬ □ X.  Under the hypothesis beta C steps into itself
  -- (a successor outside ws is in done), so (Ind) gives beta C ⇒ □ beta C,
  -- hence □ X by (L5), against ¬ □ X by (L5).

  blockNext : (C : List Val) -> C ⊆ ws -> Closed[ step ▷ ws ] C
           -> ∀[ w ∈ C ] ⊢ chi w ⇒ ○ (¬ beta done ⇒ beta C)
  blockNext C cIn cl w m = stepInto w C cov
    where
      cov : Covers (outs allStates w) done C
      cov w' m' with w' ∈ᵛ ws in eb
      ... | true  = inr (cl m (∈ᵛ-sound ws w' eb) (snd (∈-outs⁻ allStates w m')))
      ... | false = inl (covered w' eb (succInUst (cIn w m) m'))

  blockRef : (C : List Val) -> (∀[ w ∈ C ] ⊢ chi w ⇒ ○ (¬ beta done ⇒ beta C))
          -> Missed C -> ⊢ □ ¬ beta done ⇒ ¬ beta C
  blockRef C next ms =
    contradictUnder (indUnder (betaElimPC C next))
                    (□Mono (betaElimPC C eachX))
                    (betaElimPC C each¬□)
    where open Missed ms

  -- certFold's block step, with what the missed set says (missed); a block
  -- that steps only into itself is refuted outright.

  blockStep : (C : List Val) (f : Subset Val) -> f ∈ evPreds -> C ⊆ ws
           -> Closed[ step ▷ ws ] C -> None f C -> Removal (ws ∖ C)
  blockStep C f mf cIn cl mis = bySuccessors (selfContained C) refl
    where
      ms : Missed C
      ms = missed C f mf mis

      bySuccessors : (b : Bool) -> selfContained C ≡ b -> Removal (ws ∖ C)
      bySuccessors true  e =
        removedWith (removeOutright C C (λ z mz _ -> mz) (blockOutright C next ms))
                (stepNotes C (beta C) next) true (_ , blockOutright C next ms)
        where
          next : ∀[ w ∈ C ] ⊢ chi w ⇒ ○ beta C
          next w m = stepWithin w C (selfContained-sound C e w m)
      bySuccessors false _ =
        removedWith (removeBy C C (λ z mz _ -> mz) (blockRef C next ms))
                (stepNotes C (¬ beta done ⇒ beta C) next) false (_ , blockRef C next ms)
        where
          next : ∀[ w ∈ C ] ⊢ chi w ⇒ ○ (¬ beta done ⇒ beta C)
          next = blockNext C cIn cl

------------------------------------------------------------------------
-- A certificate for Ust refutes P: certFold carries Fresh, then Removed,
-- from Ust to the empty subgraph, where done holds all of Ust, and closePC
-- concludes.  If nothing was removed, Ust is empty, and beta [] is ⊥.

Known : Subgraph -> Set
Known ws = Removed ws ⊎ Fresh ws

certFoldKnown : (ws : Subgraph) -> Cert evPreds ws -> Known ws -> Known []
certFoldKnown ws c =
  certFold evPreds Known
    (λ ws C x mx e same ->
       [ (λ s -> inl (Removal.after (sinkStep ws s C x mx e same)))
       , (λ s -> inl (Removal.after (firstSink ws s C x mx e same))) ])
    (λ ws C f mf cIn cl mis ->
       [ (λ s -> inl (Removal.after (blockStep ws s C f mf cIn cl mis)))
       , (λ s -> inl (Removal.after (firstBlock ws s C f mf cIn cl mis))) ])
    c

nothingRemoved : Fresh Ust
nothingRemoved = freshAs (λ z m -> m) (λ z e mz -> ∈ᵛ-false Ust z e mz)

-- The last step: done covers Ust (or nothing was removed, and Ust is
-- empty), so closePC refutes P and concludes C.
closeKnown : (C : Formula) -> Tautology (¬ P ⇒ C) -> Known [] -> ⊢ C
closeKnown C into (inl s) = closePC done (λ z mz -> covered z refl mz) C into (mp □Elim refuted)
  where open Removed s
closeKnown C into (inr s) = closePC [] (λ z mz -> emptyElim (Fresh.full s z refl mz)) C into ¬⊥

certRefutesP : (C : Formula) -> Tautology (¬ P ⇒ C) -> Cert evPreds Ust -> ⊢ C
certRefutesP C into c = closeKnown C into (certFoldKnown Ust c (inr nothingRemoved))

------------------------------------------------------------------------
-- The removals one by one, for printing (off the proof path): the states
-- of each, why it goes, the states removed before it, and the pieces of its
-- refutation, each the derivation the proof uses: its step lemmas, for a
-- block what holds throughout it and what it promises, the refutation, and
-- the derivation of  □ ¬ beta done  after it.

data Why : Set where
  isSink   : Why
  promises : Eventuality -> Why

record RemovalNote : Set where
  constructor removalNote
  field
    states     : List Val
    why        : Why
    before     : List Val                -- the states removed before it
    steps      : List StepNote
    outright   : Bool                    -- refuted with no hypothesis
    holds      : Formula                 -- X, for a block (⊥ for a sink)
    keeps      : List (Val × Proved)     -- chi z ⇒ X
    promised   : List (Val × Proved)     -- chi z ⇒ ¬ □ X
    refutation : Proved
    after      : Formula                 -- □ ¬ beta (the states removed so far)
    refutes    : ⊢ after

private
  Traced : Subgraph -> Set
  Traced ws = Known ws × List RemovalNote

  -- what a block keeps and promises, per state
  pieces : (C : List Val) -> Missed C -> List (Val × Proved) × List (Val × Proved)
  pieces C (missedAs e X eachX each¬□) =
    mapIn C (λ z m -> z , _ , eachX z m) , mapIn C (λ z m -> z , _ , each¬□ z m)

  noted : (Zs : List Val) -> Why -> List Val -> Formula
       -> List (Val × Proved) × List (Val × Proved) -> {ws : Subgraph} -> Removal ws
       -> List RemovalNote -> Traced ws
  noted Zs w bef X (ks , ps) (removedWith s sts o r) ns =
    inl s , ns ++ removalNote Zs w bef sts o X ks ps r _ (Removed.refuted s) ∷ []

  doneOf : {ws : Subgraph} -> Known ws -> List Val
  doneOf (inl s) = Removed.done s
  doneOf (inr s) = []

-- The notes, with what is known after the last removal: a printer takes
-- the notes and, by closeKnown, the conclusion from this one fold, so the
-- removals' derivations are built once.  certTrace is the notes alone.
certTraced : Cert evPreds Ust -> Known [] × List RemovalNote
certTraced c = certFold evPreds Traced sinkT blockT c (inr nothingRemoved , [])
  where
    sinkT : (ws : Subgraph) (C : List Val) (x : Val) -> x ∈ ws -> Sink ws x
         -> (∀[ y ∈ C ] y ≡ x) -> Traced ws -> Traced (ws ∖ C)
    sinkT ws C x mx e same (k , ns) =
      noted (x ∷ []) isSink (doneOf k) ⊥ ([] , [])
        ([ (λ s -> sinkStep ws s C x mx e same) , (λ s -> firstSink ws s C x mx e same) ] k)
        ns

    blockT : (ws : Subgraph) (C : List Val) (f : Subset Val) -> f ∈ evPreds -> C ⊆ ws
          -> Closed[ step ▷ ws ] C -> None f C -> Traced ws -> Traced (ws ∖ C)
    blockT ws C f mf cIn cl mis (k , ns) =
      noted C (promises (Missed.promise (missed C f mf mis))) (doneOf k)
        (Missed.X (missed C f mf mis)) (pieces C (missed C f mf mis))
        ([ (λ s -> blockStep ws s C f mf cIn cl mis)
         , (λ s -> firstBlock ws s C f mf cIn cl mis) ] k)
        ns

certTrace : Cert evPreds Ust -> List RemovalNote
certTrace c = snd (certTraced c)

------------------------------------------------------------------------
-- The search, run on the whole state set rather than on what one vertex
-- reaches, because the refutation has to cover every state of Ust.

-- sccGraph names Ust once and passes it on: each mention of a top-level
-- definition is computed afresh, and the search and its pool both need it.
sccGraphOn : (us : Subgraph) -> FairIn evPreds us ⊎ Cert evPreds us
sccGraphOn us = fairOrCert evPreds us (∈ᵛ-complete us) (listFinite us)

sccGraph : FairIn evPreds Ust ⊎ Cert evPreds Ust
sccGraph = sccGraphOn Ust
