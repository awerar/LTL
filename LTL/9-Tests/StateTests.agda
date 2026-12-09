{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.9-Tests.StateTests -- the state space the procedure builds, checked
-- by refl on small formulas: subformulas, atoms, rows, states, successors
-- and the explored states Ust.  One section per module, in dependency
-- order.  Each check is named for its formula, then what it shows.

module LTL.9-Tests.StateTests where

open import LTL.8-Procedures.Everything
open import LTL.9-Tests.Formulas

------------------------------------------------------------------------
-- LTL.2-Syntax.Formula (subformulas)

-- sub produces duplicates.  For Ben-Ari's  □ p ⇒ ○ □ p  it is
--
--   [ □ p ⇒ ○ □ p , □ p , p , ○ □ p , □ p , p ]
--
-- with □ p and p each twice.  A state is a row over the atoms, which have no
-- repetition, so the duplicates only repeat literals of chi.

benAri-sub-length : length (sub benAri) ≡ 6
benAri-sub-length = refl

benAri-sub-duplicate : nth (sub benAri) 1 ⊥ ≡ nth (sub benAri) 4 ⊥
benAri-sub-duplicate = refl

------------------------------------------------------------------------
-- LTL.2-Syntax.Skel (atoms)

-- The atoms of benAri, in order of first occurrence, are the positions of
-- its states: 8 rows, not the 64 vectors over sub benAri.  Its one argument
-- of □, p, is listed once, though □ p occurs twice.

benAri-atoms : atoms benAri ≡ □ pv ∷ pv ∷ ○ □ pv ∷ []
benAri-atoms = refl

benAri-rows : length (rows (atoms benAri)) ≡ 8
benAri-rows = refl

benAri-boxes : boxes benAri ≡ pv ∷ []
benAri-boxes = refl

------------------------------------------------------------------------
-- LTL.5-States.State

-- ◇ p is  ¬ □ ¬ p , whose atoms are  [ □ ¬ p , p ] .  The state condition
-- excludes the row with □ ¬ p and p both true, leaving three states.

◇p-states : length (allStates ◇p) ≡ 3
◇p-states = refl

-- The negation of benAri, the input the procedure runs on: its 3 atoms give
-- 8 rows, and the state condition filters them to 6 states.

¬benAri-rows : length (rows (atoms (¬ benAri))) ≡ 8
¬benAri-rows = refl

¬benAri-states : length (allStates (¬ benAri)) ≡ 6
¬benAri-states = refl

------------------------------------------------------------------------
-- LTL.5-States.Step

-- For ◇ p the three states, writing the bits of  [ □ ¬ p , p ] , are, in the
-- order of allStates ◇p:
--
--   1 0   ◇ p false, so p fails forever
--   0 1   p holds now
--   0 0   p fails now, ◇ p still pending
--
-- Every state has a successor.

◇p-successors : map (λ v -> length (outs ◇p (allStates ◇p) v)) (allStates ◇p) ≡
                1 ∷ 3 ∷ 2 ∷ []
◇p-successors = refl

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

¬benAri-successors
  : map (λ v -> length (outs (¬ benAri) (allStates (¬ benAri)) v)) (allStates (¬ benAri)) ≡
    2 ∷ 0 ∷ 0 ∷ 4 ∷ 2 ∷ 4 ∷ []
¬benAri-successors = refl

------------------------------------------------------------------------
-- LTL.5-States.Closure

-- ¬ benAri is unsatisfiable.  Ust holds only E, the one state containing
-- ¬ benAri, and E has no successor.  (T2) makes  □ p  and  ¬ ○ □ p
-- contradict in a single step, so no loop invariant is needed.

¬benAri-explored : length (Ust (¬ benAri)) ≡ 1
¬benAri-explored = refl

-- bnb =  □ p ⇒ □ ○ p .  The closure of the states containing ¬ bnb has two
-- members, differing only at ○ p.  The one with ○ p false has no successor;
-- the other loops to itself, and the eventuality ¬ □ ○ p pending there is
-- fulfilled nowhere (bnb-certificate in LTL.9-Tests.DecideTests).

¬bnb-explored : length (Ust (¬ bnb)) ≡ 2
¬bnb-explored = refl

------------------------------------------------------------------------
-- Until

-- The atoms of uEv are p U q, its arguments, and □ ¬ q; its one until is
-- (p , q).

uEv-atoms : atoms uEv ≡ pv U qv ∷ pv ∷ qv ∷ □ ¬ qv ∷ []
uEv-atoms = refl

uEv-untils : untils uEv ≡ (pv , qv) ∷ []
uEv-untils = refl

-- Of the 16 rows over those atoms, the state instances  □ ¬ q ⇒ ¬ q ,
-- q ⇒ p U q  and  p U q ⇒ p ∨ q  leave 8: two where q holds (p free), and
-- six where it fails (□ ¬ q free, and p U q only with p).

uEv-states : length (allStates uEv) ≡ 8
uEv-states = refl

------------------------------------------------------------------------
-- axK2 =  □ (p ∨ q) ⇒ □ p ∨ □ q : sub of its negation repeats subformulas,
-- but there are only five atoms,  [ □ (p ∨ q) , p , q , □ p , □ q ] , so 32
-- rows, 17 of them states; 8 are explored.  Its countermodel is in
-- LTL.9-Tests.DecideTests.

¬axK2-sizes : length (sub (¬ axK2)) ∷ length (atoms (¬ axK2))
              ∷ length (rows (atoms (¬ axK2))) ∷ length (allStates (¬ axK2))
              ∷ length (Ust (¬ axK2)) ∷ [] ≡ 11 ∷ 5 ∷ 32 ∷ 17 ∷ 8 ∷ []
¬axK2-sizes = refl
