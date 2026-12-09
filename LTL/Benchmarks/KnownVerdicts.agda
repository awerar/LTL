{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.Benchmarks.KnownVerdicts -- decide against verdicts settled
-- independently: the forty-six statements of Figure 11 of Schmitt and
-- Goubault-Larrecq, "Linear Temporal Logic" (page 14), in the box/diamond
-- fragment, defined in LTL.Tests.Formulas under the figure's names.
--
-- The proof says decide is correct against Statement; this checks Statement
-- against the literature.  Each verdict states the branch decide takes:
-- isProof = true means it returned a derivation, false a lasso
-- countermodel.  The twenty-two marked valid in the figure (S, G, pb5,
-- lin1, Dum, Dum1-4, D, 4, 4M, G0, H, H+, L, L+, L++, X, K3, K4, K5) are
-- exactly the twenty-two that come out true here.  Then two countermodels
-- read off, and one direction of K5 beyond the figure, the largest state
-- space here.
--
-- The file takes about 26 s to check; the figure reports 0.017-0.083 s per
-- formula for a procedure written in ML, while these run in Agda's
-- evaluator with no extraction.

module LTL.Benchmarks.KnownVerdicts where

open import LTL.8-Procedures.Everything
open import LTL.9-Display.Inspect
open import LTL.Tests.Formulas
open import LTL.Tests.Readouts

------------------------------------------------------------------------
-- The verdicts, in the figure's order

axT-verdict : isProof (decide axT) ≡ true
axT-verdict = refl

pb2-verdict : isProof (decide pb2) ≡ false
pb2-verdict = refl

axG-verdict : isProof (decide axG) ≡ true
axG-verdict = refl

axM-verdict : isProof (decide axM) ≡ false
axM-verdict = refl

axM2-verdict : isProof (decide axM2) ≡ false
axM2-verdict = refl

axM3-verdict : isProof (decide axM3) ≡ false
axM3-verdict = refl

pb5-verdict : isProof (decide pb5) ≡ true
pb5-verdict = refl

lin1-verdict : isProof (decide lin1) ≡ true
lin1-verdict = refl

axDum-verdict : isProof (decide axDum) ≡ true
axDum-verdict = refl

axDum1-verdict : isProof (decide axDum1) ≡ true
axDum1-verdict = refl

axDum2-verdict : isProof (decide axDum2) ≡ true
axDum2-verdict = refl

axDum3-verdict : isProof (decide axDum3) ≡ true
axDum3-verdict = refl

axDum4-verdict : isProof (decide axDum4) ≡ true
axDum4-verdict = refl

axD-verdict : isProof (decide axD) ≡ true
axD-verdict = refl

ax4-verdict : isProof (decide ax4) ≡ true
ax4-verdict = refl

ax4M-verdict : isProof (decide ax4M) ≡ true
ax4M-verdict = refl

ax5-verdict : isProof (decide ax5) ≡ false
ax5-verdict = refl

ax5M-verdict : isProof (decide ax5M) ≡ false
ax5M-verdict = refl

axB-verdict : isProof (decide axB) ≡ false
axB-verdict = refl

axBM-verdict : isProof (decide axBM) ≡ false
axBM-verdict = refl

axG0-verdict : isProof (decide axG0) ≡ true
axG0-verdict = refl

axH-verdict : isProof (decide axH) ≡ true
axH-verdict = refl

axHplus-verdict : isProof (decide axHplus) ≡ true
axHplus-verdict = refl

axL-verdict : isProof (decide axL) ≡ true
axL-verdict = refl

axLplus-verdict : isProof (decide axLplus) ≡ true
axLplus-verdict = refl

axLplusplus-verdict : isProof (decide axLplusplus) ≡ true
axLplusplus-verdict = refl

axPt-verdict : isProof (decide axPt) ≡ false
axPt-verdict = refl

axW-verdict : isProof (decide axW) ≡ false
axW-verdict = refl

axZ-verdict : isProof (decide axZ) ≡ false
axZ-verdict = refl

axGrz-verdict : isProof (decide axGrz) ≡ false
axGrz-verdict = refl

axGrz1-verdict : isProof (decide axGrz1) ≡ false
axGrz1-verdict = refl

axGrz2-verdict : isProof (decide axGrz2) ≡ false
axGrz2-verdict = refl

axGrz3-verdict : isProof (decide axGrz3) ≡ false
axGrz3-verdict = refl

axGrz4-verdict : isProof (decide axGrz4) ≡ false
axGrz4-verdict = refl

axGrz5-verdict : isProof (decide axGrz5) ≡ false
axGrz5-verdict = refl

axF-verdict : isProof (decide axF) ≡ false
axF-verdict = refl

axHs-verdict : isProof (decide axHs) ≡ false
axHs-verdict = refl

axP-verdict : isProof (decide axP) ≡ false
axP-verdict = refl

axR-verdict : isProof (decide axR) ≡ false
axR-verdict = refl

axX-verdict : isProof (decide axX) ≡ true
axX-verdict = refl

axZem-verdict : isProof (decide axZem) ≡ false
axZem-verdict = refl

axK1-verdict : isProof (decide axK1) ≡ false
axK1-verdict = refl

axK2-verdict : isProof (decide axK2) ≡ false
axK2-verdict = refl

axK3-verdict : isProof (decide axK3) ≡ true
axK3-verdict = refl

axK4-verdict : isProof (decide axK4) ≡ true
axK4-verdict = refl

axK5-verdict : isProof (decide axK5) ≡ true
axK5-verdict = refl

------------------------------------------------------------------------
------------------------------------------------------------------------
-- Two of the countermodels, read off.
--
-- cmTrace evaluates a chosen formula at the successive stages of the run, and
-- cmShape says where the run starts repeating: with cmShape Q c = s , n the
-- run is v0, then the s states of the stem, then the n states of the cycle
-- forever, so it is periodic from stage  1 + s  with period n.  cmTrace uses the
-- evaluation that LTL.8-Procedures.Correct carries over to Statement's
-- semantics, so "cmTrace Q c Q 1 = false ∷ []" and cmUnderivable are the same
-- fact.

------------------------------------------------------------------------
-- pb2 = p ⇒ □ p.  Its lasso has shape 2 , 1, so the run is periodic from stage 3
-- with period 1:
--
--    p       1  0  1  1  1  1  1  1  ...
--    □ p     0  0  1  1
--    pb2     0  1  1  1
--
-- p holds now and fails next, which refutes □ p now; from stage 2 on p holds
-- forever.  The single false at stage 0 is the countermodel.

pb2-countermodel : Countermodel pb2
pb2-countermodel = countermodelFrom (decide pb2) refl

pb2-shape : cmShape pb2 pb2-countermodel ≡ (2 , 1)
pb2-shape = refl

pb2-trace-p : cmTrace pb2 pb2-countermodel pv 8 ≡
              true ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
pb2-trace-p = refl

pb2-trace-□p : cmTrace pb2 pb2-countermodel (□ pv) 4 ≡ false ∷ false ∷ true ∷ true ∷ []
pb2-trace-□p = refl

pb2-trace : cmTrace pb2 pb2-countermodel pb2 4 ≡ false ∷ true ∷ true ∷ true ∷ []
pb2-trace = refl

------------------------------------------------------------------------
-- axM2 = ◇ □ (p ⇒ □ p).  Its lasso has shape 0 , 3: the stem is empty and the run
-- is periodic from stage 1 with period 3:
--
--    p            1  1  0  1  1  0  1  1  ...
--    p ⇒ □ p      0  0  1  0  0  1  0  0
--    axM2         0  0  0  0
--
-- p fails at stages 2, 5, 8, ..., so □ p is false everywhere and p ⇒ □ p
-- fails wherever p holds, infinitely often.  So □ (p ⇒ □ p) holds nowhere and
-- axM2 is false at every stage, not just at stage 0.

axM2-countermodel : Countermodel axM2
axM2-countermodel = countermodelFrom (decide axM2) refl

axM2-shape : cmShape axM2 axM2-countermodel ≡ (0 , 3)
axM2-shape = refl

axM2-trace-p : cmTrace axM2 axM2-countermodel pv 8 ≡
               true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ true ∷ true ∷ []
axM2-trace-p = refl

axM2-trace-step : cmTrace axM2 axM2-countermodel (pv ⇒ □ pv) 8 ≡
                  false ∷ false ∷ true ∷ false ∷ false ∷ true ∷ false ∷ false ∷ []
axM2-trace-step = refl

axM2-trace : cmTrace axM2 axM2-countermodel axM2 4 ≡ false ∷ false ∷ false ∷ false ∷ []
axM2-trace = refl

------------------------------------------------------------------------
-- Beyond the figure: the half of K5 that carries the content,
--
--   □ ◇ (p ∨ q)  ⇒  □ ◇ p  ∨  □ ◇ q
--
-- if p or q holds infinitely often, then one of them does.  On paper this is a
-- pigeonhole argument about an infinite run; here nothing is coinductive.
--
-- sub of the negation has length 20, so the naive state space is 2^20 vectors.
-- The atoms are p, q and the six box-subformulas
--
--    □ ¬ (p ∨ q) , □ ◇ (p ∨ q) , □ ¬ p , □ ◇ p , □ ¬ q , □ ◇ q
--
-- so there are 256 rows, 59 of them states, and the closure of those
-- containing the negation has 9 members.  The certificate removes them in four
-- blocks and no sinks, so every step of the refutation is blockStep.

axK5fwd : Formula
axK5fwd = □ ◇ (pv ∨ qv) ⇒ □ ◇ pv ∨ □ ◇ qv

axK5fwd-sub : length (sub (¬ axK5fwd)) ≡ 20
axK5fwd-sub = refl

axK5fwd-atoms : length (atoms (¬ axK5fwd)) ≡ 8
axK5fwd-atoms = refl

axK5fwd-rows : length (rows (atoms (¬ axK5fwd))) ≡ 256
axK5fwd-rows = refl

axK5fwd-states : length (allStates (¬ axK5fwd)) ≡ 59
axK5fwd-states = refl

axK5fwd-explored : length (Ust (¬ axK5fwd)) ≡ 9
axK5fwd-explored = refl

-- the certificate: four blocks, then nothing is left

axK5fwd-certificate : sccShape axK5fwd ≡
             removedUnfair ∷ removedUnfair ∷ removedUnfair ∷ removedUnfair ∷ emptied ∷ []
axK5fwd-certificate = refl

axK5fwd-verdict : isProof (decide axK5fwd) ≡ true
axK5fwd-verdict = refl
