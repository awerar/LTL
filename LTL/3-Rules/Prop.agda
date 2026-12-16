{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.3-Rules.Prop -- the propositional rules the procedure uses: (L1)
-- transitivity, double negation, conjunction, the two halves of a
-- biconditional, the refutations under a hypothesis that close a removal,
-- and modus ponens along a chain; and mergePC, which folds a pc node with
-- no premises into the pc node using it.
--
-- Each rule is one pc node at a scheme (pcScheme, LTL.2-Syntax.Deriv),
-- closed by modus ponens against its premises: the scheme is a small
-- formula over the variables a, b, c, d, checked by refl, and Agda reads
-- the instance off the premises.  So a rule costs its premises and a
-- constant, which is what keeps the generated derivations short.

module LTL.3-Rules.Prop where

open import LTL.2-Syntax.Deriv public
open import LTL.2-Syntax.SkelLemmas using (⇒List)

-- The formulas the signatures below leave implicit.

private variable
  A B C D : Formula

-- The variables of the schemes.

private
  a b c d : Formula
  a = var 0
  b = var 1
  c = var 2
  d = var 3

------------------------------------------------------------------------
-- Under an antecedent

-- (L1)
⇒Trans : ⊢ A ⇒ B -> ⊢ B ⇒ C -> ⊢ A ⇒ C
⇒Trans f g =
  mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ []) ((a ⇒ b) ⇒ (b ⇒ c) ⇒ a ⇒ c) refl) f) g

-- Two consequences of C, combined by a two-premise implication.
combine : ⊢ C ⇒ A -> ⊢ C ⇒ B -> ⊢ A ⇒ B ⇒ D -> ⊢ C ⇒ D
combine f g h =
  mp (mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ [])
                       ((c ⇒ a) ⇒ (c ⇒ b) ⇒ (a ⇒ b ⇒ d) ⇒ c ⇒ d) refl) f) g) h

------------------------------------------------------------------------
-- Negation

-- Double negation as a side condition, for a pc node that ends in it.
dneTaut : Tautology (¬ ¬ A ⇒ A)
dneTaut {A} = instantiate-taut (A ∷ []) (¬ ¬ a ⇒ a) (isTaut-sound (¬ ¬ a ⇒ a) refl)

¬⊥ : ⊢ ¬ ⊥
¬⊥ = pcScheme [] (¬ ⊥) refl

-- A formula that implies both B and ¬ B is refuted.
refute : ⊢ C ⇒ B -> ⊢ C ⇒ ¬ B -> ⊢ ¬ C
refute f g =
  mp (mp (pcScheme (_ ∷ _ ∷ []) ((a ⇒ b) ⇒ (a ⇒ ¬ b) ⇒ ¬ a) refl) f) g

-- A refutation passes back along an implication.
modusTollens : ⊢ A ⇒ B -> ⊢ ¬ B -> ⊢ ¬ A
modusTollens f g =
  mp (mp (pcScheme (_ ∷ _ ∷ []) ((a ⇒ b) ⇒ ¬ b ⇒ ¬ a) refl) f) g

-- Refutations under a hypothesis D.  A formula that, under D, implies a
-- refuted one is refuted under D.
refuteUnder : ⊢ D ⇒ A ⇒ B -> ⊢ ¬ B -> ⊢ D ⇒ ¬ A
refuteUnder f g =
  mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ []) ((c ⇒ a ⇒ b) ⇒ ¬ b ⇒ c ⇒ ¬ a) refl) f) g

-- A formula that, under D, implies B, where B implies C and the formula
-- implies ¬ C, is refuted under D.
contradictUnder : ⊢ D ⇒ A ⇒ B -> ⊢ B ⇒ C -> ⊢ A ⇒ ¬ C -> ⊢ D ⇒ ¬ A
contradictUnder f g h =
  mp (mp (mp (pcScheme (_ ∷ _ ∷ _ ∷ _ ∷ [])
                       ((d ⇒ a ⇒ b) ⇒ (b ⇒ c) ⇒ (a ⇒ ¬ c) ⇒ d ⇒ ¬ a) refl) f) g) h

------------------------------------------------------------------------
-- Conjunction

∧Fst : ⊢ A ∧ B ⇒ A
∧Fst = pcScheme (_ ∷ _ ∷ []) (a ∧ b ⇒ a) refl

∧Snd : ⊢ A ∧ B ⇒ B
∧Snd = pcScheme (_ ∷ _ ∷ []) (a ∧ b ⇒ b) refl

------------------------------------------------------------------------
-- Biconditional: its forward and backward halves.

⇔Fwd : ⊢ (A ⇔ B) ⇒ A ⇒ B
⇔Fwd = pcScheme (_ ∷ _ ∷ []) ((a ⇔ b) ⇒ a ⇒ b) refl

⇔Bwd : ⊢ (A ⇔ B) ⇒ B ⇒ A
⇔Bwd = pcScheme (_ ∷ _ ∷ []) ((a ⇔ b) ⇒ b ⇒ a) refl

------------------------------------------------------------------------
-- A chain  A1 ⇒ ... ⇒ An ⇒ C  with every Ai derived gives C, one modus
-- ponens per premise.  The pc nodes about lists (LTL.5-States.State,
-- LTL.5-States.CompletePC) are such chains.

mpChain : (As : List Formula) -> (∀[ X ∈ As ] ⊢ X) -> ⊢ ⇒List As C -> ⊢ C
mpChain []       h d = d
mpChain (X ∷ Xs) h d = mpChain Xs (λ Y m -> h Y (there m)) (mp d (h X here))

------------------------------------------------------------------------
-- Merging pc nodes.  A pc node whose premise is a pc node with no premises
-- of its own is one pc node: if A and A ⇒ B are tautologies, so is B.
-- mergePC does this throughout a derivation, so a line that cites nothing
-- is folded into the line that uses it.  It proves the same formula, and
-- each derivation is still used once.

private
  -- A derivation read as a pc node with the derivations of its premises,
  -- in order, or as anything else.
  data Node (B : Formula) : Set where
    pcNode : (As : List Formula) -> Tautology (⇒List As B) -> (∀[ X ∈ As ] ⊢ X)
          -> Node B
    other  : ⊢ B -> Node B

  build : Node B -> ⊢ B
  build (pcNode As t h) = mpChain As h (pc t)
  build (other d)       = d

  -- Under one reading, a chain read true carries an implication of its end.
  chainMap : (ρ : Formula -> Bool) (As : List Formula)
          -> (evalSkel ρ A ≡ true -> evalSkel ρ B ≡ true)
          -> evalSkel ρ (⇒List As A) ≡ true -> evalSkel ρ (⇒List As B) ≡ true
  chainMap ρ []       f e = f e
  chainMap ρ (X ∷ Xs) f e = ⇒ᵇ-intro _ _ λ eX -> chainMap ρ Xs f (⇒ᵇ-mp _ _ e eX)

  ⇒List-snoc : (As : List Formula) (A B : Formula)
            -> ⇒List (As ++ A ∷ []) B ≡ ⇒List As (A ⇒ B)
  ⇒List-snoc []       A B = refl
  ⇒List-snoc (X ∷ Xs) A B = cong (λ Y -> X ⇒ Y) (⇒List-snoc Xs A B)

  snoc : (As : List Formula) -> (∀[ X ∈ As ] ⊢ X) -> ⊢ A -> ∀[ X ∈ As ++ A ∷ [] ] ⊢ X
  snoc As h a X m with ∈-++⁻ As (_ ∷ []) m
  ... | inl mX          = h X mX
  ... | inr here        = a
  ... | inr (there ())

  -- A pc node meets its next premise: one with no premises of its own is
  -- folded in, any other is kept.
  premise : (As : List Formula) -> Tautology (⇒List As (A ⇒ B)) -> (∀[ X ∈ As ] ⊢ X)
         -> Node A -> Node B
  premise As t h (pcNode [] u _) =
    pcNode As (λ ρ -> chainMap ρ As (λ e -> ⇒ᵇ-mp _ _ e (u ρ)) (t ρ)) h
  premise {A} {B} As t h (pcNode (X ∷ Xs) u k) =
    pcNode (As ++ A ∷ []) (subst Tautology (sym (⇒List-snoc As A B)) t)
           (snoc As h (build (pcNode (X ∷ Xs) u k)))
  premise {A} {B} As t h (other e) =
    pcNode (As ++ A ∷ []) (subst Tautology (sym (⇒List-snoc As A B)) t) (snoc As h e)

  apply : Node (A ⇒ B) -> Node A -> Node B
  apply (pcNode As t h) e = premise As t h e
  apply (other d)       e = other (mp d (build e))

  view : ⊢ B -> Node B
  view (pc t)   = pcNode [] t (λ X ())
  view (mp d e) = apply (view d) (view e)
  view (gen d)  = other (gen (build (view d)))
  view k□       = other k□
  view k○       = other k○
  view exp      = other exp
  view ind      = other ind
  view lin      = other lin
  view uexp     = other uexp
  view uev      = other uev

mergePC : ⊢ A -> ⊢ A
mergePC d = build (view d)
