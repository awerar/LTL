{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.9-Tests.Checks -- the computational checks of the core modules, by refl.
--
-- One section per module, in dependency order, with small example formulas
-- (benAri, ◇P, bnb, c5, the Until targets uEv, uMono, uUnfold, uConv, ...),
-- the states and lassos computed for them, and the answers of decide.  LTL.9-Tests.GraphExamples holds the checks of
-- LTL.1-Lib.Graph and LTL.1-Lib.FairGraph.

module LTL.9-Tests.Checks where

open import LTL.Pretty    public
open import LTL.8-Procedures.Outline using (factWords)
open import LTL.8-Procedures.Everything public
open import LTL.8-Procedures.Correct public
open import LTL.9-Tests.CertShape
import LTL.Statement as S

------------------------------------------------------------------------
-- LTL.2-Syntax.Formula (subformulas)

-- sub produces duplicates.  For Ben-Ari's  □ p ⇒ ○ □ p  it is
--
--   [ □ p ⇒ ○ □ p , □ p , p , ○ □ p , □ p , p ]
--
-- with □ p and p each twice.  A state is a row over the atoms, which have no
-- repetition, so the duplicates only repeat literals of chi.

benAri : Formula
benAri = □ (var zero) ⇒ ○ □ (var zero)

subBenAri-length : length (sub benAri) ≡ 6
subBenAri-length = refl

subBenAri-dup : nth (sub benAri) 1 ⊥ ≡ nth (sub benAri) 4 ⊥
subBenAri-dup = refl

------------------------------------------------------------------------
-- LTL.2-Syntax.Skel (atoms)

-- The atoms of sub benAri, in order of first occurrence, are the positions of
-- its states: 8 rows, not the 64 vectors over sub benAri.  Its one
-- argument of □, p, is listed once, though □ p occurs twice.

atomsBenAri : atoms benAri ≡ □ var zero ∷ var zero ∷ ○ □ var zero ∷ []
atomsBenAri = refl

rows-BenAri : length (rows (atoms benAri)) ≡ 8
rows-BenAri = refl

boxesBenAri : boxes benAri ≡ var zero ∷ []
boxesBenAri = refl

------------------------------------------------------------------------
-- LTL.5-States.State

-- ◇ p is  ¬ □ ¬ p , whose atoms are  [ □ ¬ p , p ] .  The state condition
-- excludes the row with □ ¬ p and p both true, leaving three states.

◇P : Formula
◇P = ◇ (var zero)

allStates-◇P : length (allStates ◇P) ≡ 3
allStates-◇P = refl

-- The negation of Ben-Ari's formula, the input the procedure runs on: its 3
-- atoms give 8 rows, and the state condition filters them to 6 states.

¬BenAri : Formula
¬BenAri = ¬ benAri

allStates-¬BenAri : length (rows (atoms ¬BenAri)) ≡ 8
allStates-¬BenAri = refl

allStates-¬BenAri-count : length (allStates ¬BenAri) ≡ 6
allStates-¬BenAri-count = refl

------------------------------------------------------------------------
-- LTL.5-States.Step

-- For ◇ p the three states, writing the bits of  [ □ ¬ p , p ] , are, in the
-- order of allStates ◇P:
--
--   1 0   ◇ p false, so p fails forever
--   0 1   p holds now
--   0 0   p fails now, ◇ p still pending
--
-- Every state has a successor.

◇P-succ-counts : map (λ v -> length (outs ◇P (allStates ◇P) v)) (allStates ◇P) ≡
                      1 ∷ 3 ∷ 2 ∷ []
◇P-succ-counts = refl

-- For ¬ benAri the six states are, in the order rows produces them, writing
-- the bits of the atoms  [ □ p , p , ○ □ p ] :
--
--   F = 1 1 1
--   E = 1 1 0     □ p true, ○ □ p false: the only state containing ¬ benAri
--   D = 0 1 1
--   C = 0 1 0
--   B = 0 0 1
--   A = 0 0 0
--
-- E and D have no successor.

¬BenAri-succ-counts
  : map (λ v -> length (outs ¬BenAri (allStates ¬BenAri) v)) (allStates ¬BenAri) ≡
    2 ∷ 0 ∷ 0 ∷ 4 ∷ 2 ∷ 4 ∷ []
¬BenAri-succ-counts = refl

------------------------------------------------------------------------
-- LTL.5-States.Closure

-- ¬ benAri is unsatisfiable.  Ust holds only E, the one state containing
-- ¬ benAri, and E has no successor.  (T2) makes  □ p  and  ¬ ○ □ p
-- contradict in a single step, so no loop invariant is needed.

Ust-¬BenAri : length (Ust ¬BenAri) ≡ 1
Ust-¬BenAri = refl

-- A small example with an unfulfillable eventuality:
--
--   bnb  =  □ p ⇒ □ ○ p
--
-- The closure of the states containing ¬ bnb has two members, differing only
-- at ○ p.  The one with ○ p false has no successor; the other loops to
-- itself, and the eventuality ¬ □ ○ p pending there is fulfilled nowhere
-- (shape-bnb below).

bnb : Formula
bnb = □ (var zero) ⇒ □ ○ (var zero)

¬Bnb : Formula
¬Bnb = ¬ bnb

Ust-¬Bnb : length (Ust ¬Bnb) ≡ 2
Ust-¬Bnb = refl

------------------------------------------------------------------------
-- LTL.8-Procedures.Decide: the graph search

-- The certificates, as removal orders.  For Ben-Ari's formula Ust has one
-- state, a sink, so only sinkStep runs.  For  □ p ⇒ □ ○ p  one state is a
-- sink and leaves first; what remains is a block whose eventuality is
-- unfulfillable, refuted by blockRef with one invariant.

shape-benAri : sccShape benAri ≡ removedSink ∷ emptied ∷ []
shape-benAri = refl

shape-bnb : sccShape bnb ≡ removedSink ∷ removedUnfair ∷ emptied ∷ []
shape-bnb = refl

-- and the positive side: ◇ p is satisfiable, so its state set has a fair
-- component.

scc-◇P : isInl (sccGraph ◇P) ≡ true
scc-◇P = refl

------------------------------------------------------------------------
-- LTL.8-Procedures.Decide

-- Ben-Ari's formula and  □ p ⇒ □ ○ p  are valid: the answer is a derivation.
-- Both derivations are produced, so the search, certFold, sinkStep and
-- blockStep all run.

decide-benAri : isProof (decide benAri) ≡ true
decide-benAri = refl

benAriProof : ⊢ benAri
benAriProof = proofFrom (decide benAri) refl

decide-bnb : isProof (decide bnb) ≡ true
decide-bnb = refl

bnbProof : ⊢ bnb
bnbProof = proofFrom (decide bnb) refl

-- The certificates are short.  For (S),  □ p ⇒ p , Ust (¬ (□ p ⇒ p)) is
-- empty, so the derivation is the closing pc node (closePC), which ends in
-- Q itself, with the state condition discharged (its own pc node, with its
-- one instance by □Elim); the refutation of beta [], that is ¬ ⊥, has no
-- premises and is merged into it (mergePC): 7 constructors, 3 of them pc
-- nodes.

axT-size : derivSize (proofFrom (decide (□ var zero ⇒ var zero)) refl)
           ∷ derivPC (proofFrom (decide (□ var zero ⇒ var zero)) refl)
           ∷ [] ≡ 7 ∷ 3 ∷ []
axT-size = refl

-- ◇ p is not valid, and the answer is a lasso.  The procedure runs on
-- ¬ ◇ p = ¬ ¬ □ ¬ p , whose atoms are  □ ¬ p , p .  The countermodel is the
-- state  1 0  (□ ¬ p holds, p fails) looping to itself: p false forever.  The
-- stem is empty and the cycle is that state alone, which already meets the
-- one eventuality's fairness set, so no leg is added.

◇P-cmState : Val (¬ ◇P)
◇P-cmState = true ▸ false ▸ ∅

decide-◇P : isProof (decide ◇P) ≡ false
decide-◇P = refl

-- The countermodel itself; refl says the procedure answered with one.

◇P-cm : Countermodel ◇P
◇P-cm = countermodelFrom (decide ◇P) refl

-- (start , stem , cycle) of a countermodel, so one refl checks the whole lasso.
cmLasso : (Q : Formula) -> Countermodel Q
       -> Val (¬ Q) × List (Val (¬ Q)) × List (Val (¬ Q))
cmLasso Q c = Countermodel.start c , cmStem Q c , cmCycle Q c

decide-◇P-lasso : cmLasso ◇P ◇P-cm ≡
                  (◇P-cmState , [] , ◇P-cmState ∷ [])
decide-◇P-lasso = refl

◇P-shape : cmShape ◇P ◇P-cm ≡ (0 , 1)
◇P-shape = refl

-- p fails at every stage, and so does ◇ p, the formula decided.  cmTrace uses
-- the evaluation that LTL.8-Procedures.Correct carries over to Statement's
-- semantics, so this and cmUnderivable are the same fact from two ends.

◇P-trace : cmTrace ◇P ◇P-cm (var zero) 4 ≡ false ∷ false ∷ false ∷ false ∷ []
◇P-trace = refl

◇P-input : cmTrace ◇P ◇P-cm ◇P 2 ≡ false ∷ false ∷ []
◇P-input = refl

◇P-underivable : ⊢ ◇P -> Empty
◇P-underivable =
  cmUnderivable ◇P ◇P-cm

------------------------------------------------------------------------
-- c5 = □ (p ∨ q) ⇒ □ p ∨ □ q  is not valid.  sub of its negation has length
-- 13, but only five atoms,  [ □ (p ∨ q) , p , q , □ p , □ q ] : 32 rows, 17
-- of them states, and the closure of those containing the negation has 8
-- members.
--
-- Writing a state as the pair (p , q) (the other bits are determined), the
-- run is
--
--   (0,1)  ->  (1,0)  ->  (1,1)  ->  (1,1)  ->  ...
--
-- so p or q holds at every stage, while p fails at stage 0 and q at stage 1.
-- The cycle is the state where both hold.

-- The atoms p and q of c5.

cp : Formula
cp = var zero

cq : Formula
cq = var (suc zero)

c5 : Formula
c5 = □ (cp ∨ cq) ⇒ □ cp ∨ □ cq

-- q, not p
c5q : Val (¬ c5)
c5q = true ▸ false ▸ true ▸ false ▸ false ▸ ∅

-- p, not q, and p forever
c5p : Val (¬ c5)
c5p = true ▸ true ▸ false ▸ true ▸ false ▸ ∅

-- p and q, both forever
c5pq : Val (¬ c5)
c5pq = true ▸ true ▸ true ▸ true ▸ true ▸ ∅

decide-c5 : isProof (decide c5) ≡ false
decide-c5 = refl

c5-cm : Countermodel c5
c5-cm = countermodelFrom (decide c5) refl

decide-c5-lasso : cmLasso c5 c5-cm ≡
                  (c5q , c5p ∷ c5pq ∷ [] , c5pq ∷ [])
decide-c5-lasso = refl

c5-p : cmTrace c5 c5-cm cp 4 ≡ false ∷ true ∷ true ∷ true ∷ []
c5-p = refl

c5-q : cmTrace c5 c5-cm cq 4 ≡ true ∷ false ∷ true ∷ true ∷ []
c5-q = refl

------------------------------------------------------------------------
-- Until
--
-- The targets of the thesis proposal: three valid formulas, which get
-- derivations, and the invalid converse of the first, which gets a lasso.

up uq ur : Formula
up = var zero
uq = var (suc zero)
ur = var (suc (suc zero))

-- p U q promises q (an instance of (UEv), but decided like any formula)
uEv : Formula
uEv = up U uq ⇒ ◇ uq

-- U is monotone in its first argument
uMono : Formula
uMono = □ (up ⇒ ur) ⇒ up U uq ⇒ ur U uq

-- the unfolding law (UExp)
uUnfold : Formula
uUnfold = up U uq ⇔ uq ∨ up ∧ ○ (up U uq)

-- the converse of uEv: q may come without p before it
uConv : Formula
uConv = ◇ uq ⇒ up U uq

-- The atoms of uEv are p U q, its arguments, and □ ¬ q; its one until is
-- (p , q).

atoms-uEv : atoms uEv ≡ up U uq ∷ up ∷ uq ∷ □ ¬ uq ∷ []
atoms-uEv = refl

untils-uEv : untils uEv ≡ (up , uq) ∷ []
untils-uEv = refl

-- Of the 16 rows over those atoms, the state instances  □ ¬ q ⇒ ¬ q ,
-- q ⇒ p U q  and  p U q ⇒ p ∨ q  leave 8: two where q holds (p free), and
-- six where it fails (□ ¬ q free, and p U q only with p).

allStates-uEv : length (allStates uEv) ≡ 8
allStates-uEv = refl

decide-uEv : isProof (decide uEv) ≡ true
decide-uEv = refl

decide-uMono : isProof (decide uMono) ≡ true
decide-uMono = refl

decide-uUnfold : isProof (decide uUnfold) ≡ true
decide-uUnfold = refl

decide-uConv : isProof (decide uConv) ≡ false
decide-uConv = refl

uConv-cm : Countermodel uConv
uConv-cm = countermodelFrom (decide uConv) refl

-- On the countermodel neither p nor q holds at time 0 and both at time 1,
-- so p U q fails at time 0 and holds at time 1, while ◇ q holds at 0.

uConv-trace : cmTrace uConv uConv-cm up 2
            ∷ cmTrace uConv uConv-cm uq 2
            ∷ cmTrace uConv uConv-cm (up U uq) 2
            ∷ cmTrace uConv uConv-cm (◇ uq) 1
            ∷ [] ≡ (false ∷ true ∷ []) ∷ (false ∷ true ∷ []) ∷ (false ∷ true ∷ [])
                 ∷ (true ∷ []) ∷ []
uConv-trace = refl

------------------------------------------------------------------------
-- LTL.Pretty

-- The printer on a short derivation, the forward half of (Lin) at p, on the
-- connectives and abbreviations, and on a countermodel.  A pc node with the
-- modus ponens that discharges its premise is one line, and an axiom
-- instance that one line cites is named there instead: PC Lin.

pretty-linFwd : renderDeriv (linFwd {var zero}) ≡
  "⊢ ○ ¬ p ⇒ ¬ ○ p\n\n1  PC Lin  ○ ¬ p ⇒ ¬ ○ p\n"
pretty-linFwd = refl

-- Ben-Ari's formula is the (T2) fact the step lemma derives for its one
-- state, so the printed proof stops there, at that fact with its note: only
-- the lines the conclusion rests on are printed.  The organised print names
-- the state and gives the plan; the flat one is the bare derivation.

pretty-benAri : prove benAri ≡
  "⊢ □ p ⇒ ○ □ p\n\nSuppose some model satisfies ¬ (□ p ⇒ ○ □ p).  Each of its instants\nsatisfies this state, the one reachable from a state containing it:\n\n  χ₁, which contains □ p, p, ¬ ○ □ p\n\nEach state steps only to its successors:\n  χ₁   →  nothing\n\nNone of them can start a model.  In the order the proof removes them:\n  1. χ₁ has no successor, so it cannot start a model\n\nSo no model satisfies ¬ (□ p ⇒ ○ □ p), and □ p ⇒ ○ □ p is valid.\nThe derivation below proves each step; χᵢ names the state of row i.\n\nTransition facts: what each state demands of the next\n1  PC Exp  □ p ⇒ ○ □ p    -- □ p carries over to the next state\n"
pretty-benAri = refl

pretty-benAri-flat : proveFlat benAri ≡
  "⊢ □ p ⇒ ○ □ p\n\n1  PC Exp  □ p ⇒ ○ □ p\n"
pretty-benAri-flat = refl

-- A block refuted by (UEv) alone: the sketch names the promise.

pretty-until : prove (var 0 U var 1 ⇒ ◇ var 1) ≡
  "⊢ p U q ⇒ ◇ q\n\nSuppose some model satisfies ¬ (p U q ⇒ ◇ q).  Each of its instants\nsatisfies this state, the one reachable from a state containing it:\n\n  χ₁, which contains p U q, p, ¬ q, □ ¬ q\n\nEach state steps only to its successors:\n  χ₁   →  χ₁\n\nNone of them can start a model.  In the order the proof removes them:\n  1. χ₁ steps only to itself, and ¬ q holds in it; yet it promises p U q, which needs q at some point\n\nSo no model satisfies ¬ (p U q ⇒ ◇ q), and p U q ⇒ ◇ q is valid.\nThe derivation below proves each step; χᵢ names the state of row i.\n\nRemoval 1: χ₁, a block where ¬ q always holds\n1  UEv  p U q ⇒ ◇ q    -- no state contains ¬ (p U q ⇒ ◇ q): each was removed\n"
pretty-until = refl

-- A transition fact is noted by what it says, not by its rule.

pretty-facts :
  map (λ k -> noteText [] [] [] (factWords k))
    (aboutNext (var 0) ∷ boxHeld (var 0) ∷ boxFailed (var 0)
     ∷ untilHeld (var 0) (var 1) ∷ untilFailed (var 0) (var 1) ∷ []) ≡
  "what ○ p says of the next state"
  ∷ "□ p carries over to the next state"
  ∷ "¬ □ p carries over while p holds"
  ∷ "p U q carries over while q fails"
  ∷ "¬ (p U q) carries over while p holds"
  ∷ []
pretty-facts = refl

pretty-sugar :
  showFormula (□ var 0 ⇒ var 0 ∧ ○ var 0 ∧ ○ □ var 0)
   ∷ showFormula (◇ var 0 ∧ ◇ var 1 ⇒ ◇ (var 0 ∧ var 1))
   ∷ showFormula (○ ¬ var 0 ⇔ ¬ ○ var 0)
   ∷ showFormula (¬ var 0 ⇒ var 1)
   ∷ showFormula (¬ (var 0 ⇒ var 1))
   ∷ showFormula (var 0 ∧ var 1 ∨ var 2 ⇒ ⊥)
   ∷ showFormula ((var 0 ∨ var 1) ∧ ¬ (var 2 ∧ ⊤))
   ∷ showFormulaRaw (◇ var 0)
   ∷ showFormula (var 0 U var 1 ⇒ ◇ var 1)
   ∷ showFormula ((var 0 U var 1) U ¬ (var 2 U var 0))
   ∷ [] ≡
     "□ p ⇒ p ∧ ○ p ∧ ○ □ p"
   ∷ "◇ p ∧ ◇ q ⇒ ◇ (p ∧ q)"
   ∷ "○ ¬ p ⇔ ¬ ○ p"
   ∷ "¬ p ⇒ q"
   ∷ "¬ (p ⇒ q)"
   ∷ "p ∧ q ∨ r ⇒ ⊥"
   ∷ "(p ∨ q) ∧ ¬ (r ∧ ⊤)"
   ∷ "¬ □ ¬ p"
   ∷ "p U q ⇒ ◇ q"
   ∷ "(p U q) U ¬ (r U p)"
   ∷ []
pretty-sugar = refl

pretty-countermodel : prove (var 0 ⇒ □ var 0) ≡
  "⊬ p ⇒ □ p\n\nCountermodel: the formula is false at time 0.  Variables true at each time:\n    0  {p}\n    1  {}\n    2  {p}\nthen repeating forever:\n    3  {p}\n  (back to time 3)\n"
pretty-countermodel = refl

------------------------------------------------------------------------
-- LTL.8-Procedures.Correct

-- The Boolean answer of the DecisionProcedure: (S) and uEv are valid,
-- ◇ p and uConv are not.

correct-answers :
  S.DecisionProcedure.decideValid decideCorrect (□ var 0 ⇒ var 0)
  ∷ S.DecisionProcedure.decideValid decideCorrect (◇ var 0)
  ∷ S.DecisionProcedure.decideValid decideCorrect uEv
  ∷ S.DecisionProcedure.decideValid decideCorrect uConv
  ∷ [] ≡ true ∷ false ∷ true ∷ false ∷ []
correct-answers = refl
