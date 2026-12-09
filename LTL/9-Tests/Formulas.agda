{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.9-Tests.Formulas -- every named example formula, for the tests, the
-- benchmarks and tools/show-proof (which opens this module, so a name here
-- can be typed in place of a formula: tools/show-proof axG).
--
-- Definitions only, so this module checks at once.  The variables are pv,
-- qv, rv (var 0, 1, 2, printed p, q, r).  First the small examples the tests
-- run, then the forty-six statements of a published list, which
-- LTL.9-Benchmarks.KnownVerdicts decides.

module LTL.9-Tests.Formulas where

open import LTL.1-Lib.Base
open import LTL.2-Syntax.Formula

------------------------------------------------------------------------
-- The variables

pv : Formula
pv = var zero

qv : Formula
qv = var (suc zero)

rv : Formula
rv = var (suc (suc zero))

------------------------------------------------------------------------
-- Small examples

-- Ben-Ari's example of the loop invariant in his completeness proof; here
-- the contradiction is local, a state with no successor.
benAri : Formula
benAri = □ pv ⇒ ○ □ pv

-- Satisfiable and not valid: the smallest countermodel, p false forever.
◇p : Formula
◇p = ◇ pv

-- Valid, and its certificate uses both reasons: a sink, then a block whose
-- eventuality is never fulfilled.
bnb : Formula
bnb = □ pv ⇒ □ ○ pv

-- Until: three valid formulas and an invalid one, the targets of the
-- project proposal.

-- p U q promises q: an instance of (UEv), decided like any formula.
uEv : Formula
uEv = pv U qv ⇒ ◇ qv

-- U is monotone in its first argument.
uMono : Formula
uMono = □ (pv ⇒ rv) ⇒ pv U qv ⇒ rv U qv

-- The unfolding law (UExp).
uUnfold : Formula
uUnfold = pv U qv ⇔ qv ∨ pv ∧ ○ (pv U qv)

-- The converse of uEv, not valid: q may come without p before it.
uConv : Formula
uConv = ◇ qv ⇒ pv U qv

-- Not valid: p and q may each hold, at different instants.  A course's
-- lecture notes analyse it by hand; LTL.9-Benchmarks.WorkedExample compares.
eventuallyTogether : Formula
eventuallyTogether = ◇ pv ∧ ◇ qv ⇒ ◇ (pv ∧ qv)

------------------------------------------------------------------------
-- The forty-six statements of Figure 11 of Schmitt and Goubault-Larrecq,
-- "Linear Temporal Logic" (page 14), in the figure's order.  Names are the
-- figure's with the prefix ax (ax4, axHplus for H+, axLplusplus for L++),
-- which makes every name an Agda identifier and keeps the one-letter ones
-- clear of other definitions; pb2, pb5 and lin1 keep the figure's names, and
-- dumL, dumLb and dumR are the parts the Dum statements share.

axT : Formula
axT = □ pv ⇒ pv

pb2 : Formula
pb2 = pv ⇒ □ pv

axG : Formula
axG = ◇ □ pv ⇒ □ ◇ pv

axM : Formula
axM = □ ◇ pv ⇒ ◇ □ pv

axM2 : Formula
axM2 = ◇ □ (pv ⇒ □ pv)

axM3 : Formula
axM3 = □ ◇ pv ∧ □ ◇ qv ⇒ ◇ (pv ∧ qv)

pb5 : Formula
pb5 = pv ⇒ ◇ pv

lin1 : Formula
lin1 = ◇ pv ∧ ◇ qv ⇒ ◇ (pv ∧ ◇ qv) ∨ ◇ (qv ∧ ◇ pv)

-- Dummett's axiom and its four variants
dumL : Formula
dumL = □ (□ (pv ⇒ □ pv) ⇒ pv)

dumLb : Formula
dumLb = □ (□ (pv ⇒ □ pv) ⇒ □ pv)

dumR : Formula
dumR = ◇ □ pv

axDum : Formula
axDum = dumL ⇒ dumR ⇒ pv

axDum1 : Formula
axDum1 = dumL ⇒ dumR ⇒ □ pv

axDum2 : Formula
axDum2 = dumLb ⇒ dumR ⇒ pv

axDum3 : Formula
axDum3 = dumLb ⇒ dumR ⇒ □ pv

axDum4 : Formula
axDum4 = dumL ⇒ dumR ⇒ pv ∨ □ pv

axD : Formula
axD = □ pv ⇒ ◇ pv

ax4 : Formula
ax4 = □ pv ⇒ □ □ pv

ax4M : Formula
ax4M = □ pv ∧ ◇ qv ⇒ ◇ (□ pv ∧ qv)

ax5 : Formula
ax5 = ◇ pv ⇒ □ ◇ pv

ax5M : Formula
ax5M = ◇ pv ∧ ◇ qv ⇒ ◇ (◇ pv ∧ qv)

axB : Formula
axB = pv ⇒ □ ◇ pv

axBM : Formula
axBM = pv ∧ ◇ qv ⇒ ◇ (◇ pv ∧ qv)

axG0 : Formula
axG0 = ◇ (pv ∧ □ qv) ⇒ □ (pv ∨ ◇ qv)

axH : Formula
axH = □ (pv ∨ qv) ∧ □ (□ pv ∨ qv) ∧ □ (pv ∨ □ qv) ⇒ □ pv ∨ □ qv

axHplus : Formula
axHplus = □ (□ pv ∨ qv) ∧ □ (pv ∨ □ qv) ⇒ □ pv ∨ □ qv

axL : Formula
axL = □ (pv ∧ □ pv ⇒ qv) ∨ □ (qv ∧ □ qv ⇒ pv)

axLplus : Formula
axLplus = □ (□ pv ⇒ qv) ∨ □ (□ qv ⇒ pv)

axLplusplus : Formula
axLplusplus = □ (□ pv ⇒ □ qv) ∨ □ (□ qv ⇒ □ pv)

axPt : Formula
axPt = □ (pv ∨ ◇ pv) ⇒ ◇ (pv ∧ □ pv)

axW : Formula
axW = □ (□ pv ⇒ pv) ⇒ □ pv

axZ : Formula
axZ = □ (□ pv ⇒ pv) ⇒ ◇ □ pv ⇒ □ pv

axGrz : Formula
axGrz = dumL ⇒ pv

axGrz1 : Formula
axGrz1 = dumL ⇒ □ pv

axGrz2 : Formula
axGrz2 = dumLb ⇒ pv

axGrz3 : Formula
axGrz3 = dumLb ⇒ □ pv

axGrz4 : Formula
axGrz4 = dumL ⇒ pv ∨ □ pv

axGrz5 : Formula
axGrz5 = □ (□ (pv ⇒ □ qv) ⇒ □ qv) ∧ □ (□ (¬ pv ⇒ □ qv) ⇒ □ qv) ⇒ □ qv

axF : Formula
axF = (◇ □ pv ⇒ qv) ∨ □ (□ qv ⇒ pv)

axHs : Formula
axHs = pv ⇒ □ (◇ pv ⇒ pv)

axP : Formula
axP = ◇ □ ◇ pv ⇒ pv ⇒ □ pv

axR : Formula
axR = ◇ □ pv ⇒ pv ⇒ □ pv

axX : Formula
axX = □ □ pv ⇒ □ pv

axZem : Formula
axZem = □ ◇ □ pv ⇒ pv ⇒ □ pv

axK1 : Formula
axK1 = ◇ pv ⇒ □ pv

axK2 : Formula
axK2 = □ (pv ∨ qv) ⇒ □ pv ∨ □ qv

axK3 : Formula
axK3 = ◇ □ ◇ pv ⇔ □ ◇ pv

axK4 : Formula
axK4 = □ ◇ □ pv ⇔ ◇ □ pv

axK5 : Formula
axK5 = □ ◇ (pv ∨ qv) ⇔ □ ◇ pv ∨ □ ◇ qv
