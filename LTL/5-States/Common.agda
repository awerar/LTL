{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.5-States.Common -- the formula-independent base of the P-modules.
--
-- The modules from LTL.5-States.State to LTL.7-SCC.SccExtract are
-- parameterised by the formula P.  What they share that does not mention P is opened from
-- here, so that an importer who opens them unapplied does not see a spurious
-- P argument: the derived rules (LTL.3-Rules.Temporal, with the
-- propositional ones of LTL.3-Rules.Prop), the skeleton lemmas behind the pc nodes
-- (LTL.2-Syntax.SkelLemmas) and the set layer (LTL.1-Lib.ListTests,
-- LTL.1-Lib.Subsets, LTL.1-Lib.Exhaustible), and the two kinds of
-- eventuality, which name formulas but not P.
-- The valuations of P, with positions over them, are LTL.5-States.Valuation,
-- a P-module, so a P-module opens this module, Valuation at P, and its other
-- P-modules.

module LTL.5-States.Common where

open import LTL.3-Rules.Temporal  public
open import LTL.2-Syntax.SkelLemmas public
open import LTL.1-Lib.ListTests   public
open import LTL.1-Lib.Subsets     public
open import LTL.1-Lib.Exhaustible public

------------------------------------------------------------------------
-- Eventualities: promises that something happens now or later.  ev□ A is
-- the eventuality ¬ □ A, i.e. ◇ ¬ A, and evU A B the eventuality A U B, which
-- promises B.  LTL.5-States.Eventuality says when one is pending and when it
-- is fulfilled.

data Eventuality : Set where
  ev□ : Formula -> Eventuality
  evU : Formula -> Formula -> Eventuality

-- What a transition fact is about, for printing: the next-step formula ○ B,
-- or □ A, resp. A U B, which the state makes true or false.
data FactKind : Set where
  aboutNext             : Formula -> FactKind               -- ○ B
  boxHeld boxFailed     : Formula -> FactKind               -- □ A
  untilHeld untilFailed : Formula -> Formula -> FactKind    -- A U B
