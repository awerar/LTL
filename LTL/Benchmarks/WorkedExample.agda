{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.Benchmarks.WorkedExample -- one formula run through decide and
-- compared, state by state, with a hand analysis: the worked example of a
-- course's lecture 15 notes (not in the repository),
--
--     F a ∧ F b  ⇒  F (a ∧ b)
--
-- The notes analyse it by hand (appendix, pages 139-141): Sub, the locally
-- consistent states with F(a and b) = 0, their edges, and a countermodel.
--
-- THE GRAPH IS THE SAME.  Writing a state as  8a + 4b + 2 Fa + Fb , the
-- lecture's s0..s7 are 0, 1, 2, 3, 5, 7, 10, 11, and Ust of the negation is
-- exactly those eight, with the same twenty-four edges.  The lecture ASSUMES
-- F(a and b) = 0; here it follows, since the negation forces it and the
-- closure propagates it.
--
-- THE COUNTERMODEL IS NOT.  The lecture gives  s3 -> s5 -> s7 -> s7 -> ... ,
-- which is not fair: at s7, Fb = 1 and b = 0, so looping there promises b and
-- never delivers it.  (It presumably meant  s3 -> s5 -> s7 -> s5 -> ... .)
-- decide returns
--
--     s7 -> s4 -> s0 -> s0 -> ...          (loop at s0)
--
-- with a at stage 0, b at stage 1 and everything false from stage 2 on.  Its
-- cycle is the loop at s0 alone, which already meets every fairness set.
-- lecture-loop-unfair checks the objection against the fairness sets evPred
-- of LTL.5-States.Eventuality: s7 is outside F_Fb, s0 inside it, and s7
-- inside F_Fa.

module LTL.Benchmarks.WorkedExample where

open import LTL.8-Procedures.Everything
open import LTL.9-Display.Inspect
open import LTL.Tests.Formulas

------------------------------------------------------------------------
-- The formula is eventuallyTogether of LTL.Tests.Formulas, with the
-- lecture's a and b as pv and qv.  The procedure runs on its negation R.

R : Formula
R = ¬ eventuallyTogether

------------------------------------------------------------------------
-- The state space: 17 positions of sub, but only 5 atoms (a, b and the boxes
-- behind the three F's), so 32 rows and 17 states.  The closure is 8.

graph-sizes : length (sub R) ∷ length (atoms R)
             ∷ length (rows (atoms R))
             ∷ length (allStates R) ∷ length (Ust R)
             ∷ length (boxes R) ∷ [] ≡
               17 ∷ 5 ∷ 32 ∷ 17 ∷ 8 ∷ 3 ∷ []
graph-sizes = refl

------------------------------------------------------------------------
-- The eight states, in the lecture's own encoding.

bitV : Bool -> Nat -> Nat
bitV true  n = n
bitV false n = 0

num : Val R -> Nat
num v = bitV (holdsIn R v pv) 8 + bitV (holdsIn R v qv) 4
        + bitV (holdsIn R v (◇ pv)) 2 + bitV (holdsIn R v (◇ qv)) 1

-- s0 = 0, s1 = 1, s2 = 2, s3 = 3, s4 = 5, s5 = 7, s6 = 10, s7 = 11, in the
-- order the closure produces them.

graph-states : map num (Ust R) ≡ 0 ∷ 5 ∷ 1 ∷ 10 ∷ 2 ∷ 11 ∷ 7 ∷ 3 ∷ []
graph-states = refl

-- and the same profile: a and b true at two states each, Fa and Fb at five
-- each, F(a and b) at none.

graph-profile : length (filter (λ v -> holdsIn R v pv) (Ust R))
               ∷ length (filter (λ v -> holdsIn R v qv) (Ust R))
               ∷ length (filter (λ v -> holdsIn R v (◇ pv)) (Ust R))
               ∷ length (filter (λ v -> holdsIn R v (◇ qv)) (Ust R))
               ∷ length (filter (λ v -> holdsIn R v (◇ (pv ∧ qv))) (Ust R))
               ∷ [] ≡ 2 ∷ 2 ∷ 5 ∷ 5 ∷ 0 ∷ []
graph-profile = refl

------------------------------------------------------------------------
-- The twenty-four edges.  The lecture lists  s0:1 s1:2 s2:2 s3:3 s4:3 s5:5
-- s6:3 s7:5 ; here they come in the closure's order, s0 s4 s1 s6 s2 s7 s5 s3.

graph-outdegrees : map (λ v -> length (outs R (Ust R) v)) (Ust R) ≡
             1 ∷ 3 ∷ 2 ∷ 3 ∷ 2 ∷ 5 ∷ 5 ∷ 3 ∷ []
graph-outdegrees = refl

graph-edges : length (concatMap (λ v -> outs R (Ust R) v) (Ust R)) ≡ 24
graph-edges = refl

------------------------------------------------------------------------
-- The decision, and the lasso, read as (start , stem , cycle).

verdict : isProof (decide eventuallyTogether) ≡ false
verdict = refl

countermodel-found : Countermodel eventuallyTogether
countermodel-found = countermodelFrom (decide eventuallyTogether) refl

lo : Val R × List (Val R) × List (Val R)
lo = Countermodel.start countermodel-found , cmStem eventuallyTogether countermodel-found , cmCycle eventuallyTogether countermodel-found

-- Start, stem, cycle: s7, then s4 and s0, then the loop at s0.  One equation,
-- because every mention of lo re-runs the countermodel branch.  The file takes
-- about 11 s to check.

-- The triple gets its own typed definition: written inline on the left of ≡,
-- inferring the type of the Σ pair forces lo and takes over half an hour.

run-shape : Nat × List Nat × List Nat
run-shape = num (fst lo) , map num (fst (snd lo)) , map num (snd (snd lo))

run : run-shape ≡ (11 , 5 ∷ 0 ∷ [] , 0 ∷ [])
run = refl

------------------------------------------------------------------------
-- Why the lecture's path is not a countermodel.  s7 is the start of the run,
-- s0 its cycle.  z ∈ˢ evPred R (ev□ A) says the eventuality with box-argument A is
-- not pending at z or already fails there; for F b this is the lecture's own
-- F_Fb = { v | v (Fb) = 0 or v (b) = 1 } .

s7 : Val R
s7 = fst lo

s0 : Val R
s0 = nth (snd (snd lo)) zero (rowOf (λ A -> false) (atoms R))

-- s7 is outside F_Fb, so the lecture's loop at s7 cannot be fair;
-- s0 is inside it, so the loop decide returns can be;
-- and s7 IS inside F_Fa, exactly as the lecture says, since a holds there.

lecture-loop-unfair : test (evPred R (ev□ (¬ qv))) s7 ∷ test (evPred R (ev□ (¬ qv))) s0
            ∷ test (evPred R (ev□ (¬ pv))) s7 ∷ [] ≡ false ∷ true ∷ true ∷ []
lecture-loop-unfair = refl
