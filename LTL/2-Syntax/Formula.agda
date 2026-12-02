{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.2-Syntax.Formula -- formulas: variables (var n), the constants ⊤ and
-- ⊥, the connectives ¬, ⇒, ∧ and ∨, next ○ and always □, all LTL.Statement's;
-- ⇔ and ◇ are abbreviations, and ⋀ and ⋁ are ∧ and ∨ over a list.
-- Implication is ⇒ because Agda reserves →.
--
-- Also decidable equality ≡ᶠ, proved sound and complete once here; nub and
-- readingOf (LTL.2-Syntax.Skel), which looks an atom's bit up by formula,
-- rely on it.  And the subformula list sub P, with its
-- membership lemmas (sub-self, sub-¬, sub-⇒L, ...).

module LTL.2-Syntax.Formula where

open import LTL.1-Lib.Prelude public

------------------------------------------------------------------------
-- Formulas
--
-- The datatype is LTL.Statement's, so the procedure runs on exactly the formulas
-- the trusted statement talks about; so is ⇔, which its axioms use.
-- The prefix operators bind tightest, then ∧, ∨, ⇒ and ⇔, so
-- □ A ⇒ A ∧ ○ □ A  is  (□ A) ⇒ (A ∧ (○ (□ A))).

open import LTL.Statement public
  using (Formula; var; ⊤; ⊥; ¬_; _⇒_; _∧_; _∨_; ○_; □_; _⇔_)

infix  30 ◇_

------------------------------------------------------------------------
-- Further abbreviations

◇_ : Formula -> Formula
◇ A = ¬ □ ¬ A

-- Signed occurrences, and conjunction and disjunction over a list: the
-- pieces of the characteristic formula chi v (LTL.5-States.State).  The empty
-- conjunction is ⊤ and the empty disjunction is ⊥; a one-element list is its
-- element, so a non-empty list carries no ⊤ or ⊥ at its end.

lit : Formula -> Bool -> Formula
lit A b = if b then A else ¬ A

infix 30 ⋀_ ⋁_

⋀_ : List Formula -> Formula
⋀ []           = ⊤
⋀ (A ∷ [])     = A
⋀ (A ∷ B ∷ As) = A ∧ ⋀ (B ∷ As)

⋁_ : List Formula -> Formula
⋁ []           = ⊥
⋁ (A ∷ [])     = A
⋁ (A ∷ B ∷ As) = A ∨ ⋁ (B ∷ As)

------------------------------------------------------------------------
-- Decidable equality
--
-- A formula is its parts: the tag of its constructor, the number of a
-- variable, and the left and right argument (zero or ⊤ where the
-- constructor has none), and fromParts puts them back together.  A ≡ᶠ B
-- recurses on A and asks of B only its parts, so it and its proofs take one
-- clause per constructor instead of one per pair.

tag : Formula -> Nat
tag (var n) = 0
tag ⊤       = 1
tag ⊥       = 2
tag (¬ A)   = 3
tag (A ⇒ B) = 4
tag (A ∧ B) = 5
tag (A ∨ B) = 6
tag (○ A)   = 7
tag (□ A)   = 8

varArg : Formula -> Nat
varArg (var n) = n
varArg ⊤       = zero
varArg ⊥       = zero
varArg (¬ A)   = zero
varArg (A ⇒ B) = zero
varArg (A ∧ B) = zero
varArg (A ∨ B) = zero
varArg (○ A)   = zero
varArg (□ A)   = zero

leftArg : Formula -> Formula
leftArg (var n) = ⊤
leftArg ⊤       = ⊤
leftArg ⊥       = ⊤
leftArg (¬ A)   = A
leftArg (A ⇒ B) = A
leftArg (A ∧ B) = A
leftArg (A ∨ B) = A
leftArg (○ A)   = A
leftArg (□ A)   = A

rightArg : Formula -> Formula
rightArg (var n) = ⊤
rightArg ⊤       = ⊤
rightArg ⊥       = ⊤
rightArg (¬ A)   = ⊤
rightArg (A ⇒ B) = B
rightArg (A ∧ B) = B
rightArg (A ∨ B) = B
rightArg (○ A)   = ⊤
rightArg (□ A)   = ⊤

-- The last clause, no constructor's tag, is never used.  Exact splitting
-- rules out a catch-all, so it is spelled out.

fromParts : Nat -> Nat -> Formula -> Formula -> Formula
fromParts 0 n A B = var n
fromParts 1 n A B = ⊤
fromParts 2 n A B = ⊥
fromParts 3 n A B = ¬ A
fromParts 4 n A B = A ⇒ B
fromParts 5 n A B = A ∧ B
fromParts 6 n A B = A ∨ B
fromParts 7 n A B = ○ A
fromParts 8 n A B = □ A
fromParts (suc (suc (suc (suc (suc (suc (suc (suc (suc _))))))))) n A B = ⊤

fromParts-parts : (A : Formula) -> fromParts (tag A) (varArg A) (leftArg A) (rightArg A) ≡ A
fromParts-parts (var n) = refl
fromParts-parts ⊤       = refl
fromParts-parts ⊥       = refl
fromParts-parts (¬ A)   = refl
fromParts-parts (A ⇒ B) = refl
fromParts-parts (A ∧ B) = refl
fromParts-parts (A ∨ B) = refl
fromParts-parts (○ A)   = refl
fromParts-parts (□ A)   = refl

infix 4.5 _≡ᶠ_

_≡ᶠ_ : Formula -> Formula -> Bool
var n    ≡ᶠ B = (tag B ≡ⁿ 0) ∧ᵇ (n ≡ⁿ varArg B)
⊤        ≡ᶠ B = tag B ≡ⁿ 1
⊥        ≡ᶠ B = tag B ≡ⁿ 2
¬ A      ≡ᶠ B = (tag B ≡ⁿ 3) ∧ᵇ (A ≡ᶠ leftArg B)
(A ⇒ A') ≡ᶠ B = (tag B ≡ⁿ 4) ∧ᵇ (A ≡ᶠ leftArg B) ∧ᵇ (A' ≡ᶠ rightArg B)
(A ∧ A') ≡ᶠ B = (tag B ≡ⁿ 5) ∧ᵇ (A ≡ᶠ leftArg B) ∧ᵇ (A' ≡ᶠ rightArg B)
(A ∨ A') ≡ᶠ B = (tag B ≡ⁿ 6) ∧ᵇ (A ≡ᶠ leftArg B) ∧ᵇ (A' ≡ᶠ rightArg B)
○ A      ≡ᶠ B = (tag B ≡ⁿ 7) ∧ᵇ (A ≡ᶠ leftArg B)
□ A      ≡ᶠ B = (tag B ≡ⁿ 8) ∧ᵇ (A ≡ᶠ leftArg B)

------------------------------------------------------------------------
-- ≡ᶠ is reflexive, hence complete

≡ᶠ-refl : (A : Formula) -> A ≡ᶠ A ≡ true
≡ᶠ-refl (var n) = ≡ⁿ-refl n
≡ᶠ-refl ⊤       = refl
≡ᶠ-refl ⊥       = refl
≡ᶠ-refl (¬ A)   = ≡ᶠ-refl A
≡ᶠ-refl (A ⇒ B) = ∧ᵇ-intro (A ≡ᶠ A) (B ≡ᶠ B) (≡ᶠ-refl A) (≡ᶠ-refl B)
≡ᶠ-refl (A ∧ B) = ∧ᵇ-intro (A ≡ᶠ A) (B ≡ᶠ B) (≡ᶠ-refl A) (≡ᶠ-refl B)
≡ᶠ-refl (A ∨ B) = ∧ᵇ-intro (A ≡ᶠ A) (B ≡ᶠ B) (≡ᶠ-refl A) (≡ᶠ-refl B)
≡ᶠ-refl (○ A)   = ≡ᶠ-refl A
≡ᶠ-refl (□ A)   = ≡ᶠ-refl A

≡ᶠ-complete : (A B : Formula) -> A ≡ B -> A ≡ᶠ B ≡ true
≡ᶠ-complete A B refl = ≡ᶠ-refl A

------------------------------------------------------------------------
-- ≡ᶠ is sound
--
-- A B with the tag k is fromParts k applied to its parts; with those parts
-- equal to A's, it is A.

private
  withTag : (k : Nat) (B : Formula) -> tag B ≡ⁿ k ≡ true
          -> B ≡ fromParts k (varArg B) (leftArg B) (rightArg B)
  withTag k B e =
    trans (sym (fromParts-parts B))
          (cong (λ j -> fromParts j (varArg B) (leftArg B) (rightArg B))
                (≡ⁿ-sound (tag B) k e))

  -- the tag of B and one more test
  split1 : (k : Nat) (B : Formula) (b : Bool) -> (tag B ≡ⁿ k) ∧ᵇ b ≡ true
         -> (B ≡ fromParts k (varArg B) (leftArg B) (rightArg B)) × b ≡ true
  split1 k B b e = withTag k B (∧ᵇ-trueˡ (tag B ≡ⁿ k) b e) , ∧ᵇ-trueʳ (tag B ≡ⁿ k) b e

≡ᶠ-sound : (A B : Formula) -> A ≡ᶠ B ≡ true -> A ≡ B
≡ᶠ-sound (var n) B p with split1 0 B (n ≡ⁿ varArg B) p
... | eB , e = sym (trans eB (cong var (sym (≡ⁿ-sound n (varArg B) e))))
≡ᶠ-sound ⊤ B p = sym (withTag 1 B p)
≡ᶠ-sound ⊥ B p = sym (withTag 2 B p)
≡ᶠ-sound (¬ A) B p with split1 3 B (A ≡ᶠ leftArg B) p
... | eB , e = sym (trans eB (cong ¬_ (sym (≡ᶠ-sound A (leftArg B) e))))
≡ᶠ-sound (A ⇒ A') B p with split1 4 B ((A ≡ᶠ leftArg B) ∧ᵇ (A' ≡ᶠ rightArg B)) p
... | eB , e = sym (trans eB (sym (cong₂ _⇒_ (≡ᶠ-sound A _ (∧ᵇ-trueˡ _ _ e))
                                              (≡ᶠ-sound A' _ (∧ᵇ-trueʳ _ _ e)))))
≡ᶠ-sound (A ∧ A') B p with split1 5 B ((A ≡ᶠ leftArg B) ∧ᵇ (A' ≡ᶠ rightArg B)) p
... | eB , e = sym (trans eB (sym (cong₂ _∧_ (≡ᶠ-sound A _ (∧ᵇ-trueˡ _ _ e))
                                              (≡ᶠ-sound A' _ (∧ᵇ-trueʳ _ _ e)))))
≡ᶠ-sound (A ∨ A') B p with split1 6 B ((A ≡ᶠ leftArg B) ∧ᵇ (A' ≡ᶠ rightArg B)) p
... | eB , e = sym (trans eB (sym (cong₂ _∨_ (≡ᶠ-sound A _ (∧ᵇ-trueˡ _ _ e))
                                              (≡ᶠ-sound A' _ (∧ᵇ-trueʳ _ _ e)))))
≡ᶠ-sound (○ A) B p with split1 7 B (A ≡ᶠ leftArg B) p
... | eB , e = sym (trans eB (cong ○_ (sym (≡ᶠ-sound A (leftArg B) e))))
≡ᶠ-sound (□ A) B p with split1 8 B (A ≡ᶠ leftArg B) p
... | eB , e = sym (trans eB (cong □_ (sym (≡ᶠ-sound A (leftArg B) e))))

------------------------------------------------------------------------
-- Subformulas
--
-- sub P by plain structural recursion (no closure operation; it may contain
-- duplicates).  The membership lemmas all follow from sub-self and the
-- transitivity lemma sub-mono.

sub : Formula -> List Formula
sub (var n) = var n ∷ []
sub ⊤       = ⊤ ∷ []
sub ⊥       = ⊥ ∷ []
sub (¬ A)   = ¬ A ∷ sub A
sub (A ⇒ B) = A ⇒ B ∷ sub A ++ sub B
sub (A ∧ B) = A ∧ B ∷ sub A ++ sub B
sub (A ∨ B) = A ∨ B ∷ sub A ++ sub B
sub (○ A)   = ○ A ∷ sub A
sub (□ A)   = □ A ∷ sub A

------------------------------------------------------------------------
-- sub P always begins with P

sub-self : (A : Formula) -> A ∈ sub A
sub-self (var n) = here
sub-self ⊤       = here
sub-self ⊥       = here
sub-self (¬ A)   = here
sub-self (A ⇒ B) = here
sub-self (A ∧ B) = here
sub-self (A ∨ B) = here
sub-self (○ A)   = here
sub-self (□ A)   = here

------------------------------------------------------------------------
-- Transitivity: sub is closed under passing to subformulas of its members.
-- The here cases are all  k  itself, since there Q is P.

sub-mono : (P : Formula) -> ∀ⁱ[ Q ∈ sub P ] ∀ⁱ[ X ∈ sub Q ] X ∈ sub P

-- a binary connective: sub of each argument sits inside the tail

private
  sub-mono₂ : (A B : Formula) {X Q : Formula} -> Q ∈ sub A ++ sub B -> X ∈ sub Q
            -> X ∈ sub A ++ sub B
  sub-mono₂ A B h k =
    [ (λ h1 -> ∈-++⁺ˡ (sub A) (sub B) (sub-mono A h1 k))
    , (λ h2 -> ∈-++⁺ʳ (sub A) (sub B) (sub-mono B h2 k))
    ] (∈-++⁻ (sub A) (sub B) h)

sub-mono (var n) here       k = k
sub-mono (var n) (there ()) k
sub-mono ⊤       here       k = k
sub-mono ⊤       (there ()) k
sub-mono ⊥       here       k = k
sub-mono ⊥       (there ()) k
sub-mono (¬ A)   here       k = k
sub-mono (¬ A)   (there h)  k = there (sub-mono A h k)
sub-mono (A ⇒ B) here       k = k
sub-mono (A ⇒ B) (there h)  k = there (sub-mono₂ A B h k)
sub-mono (A ∧ B) here       k = k
sub-mono (A ∧ B) (there h)  k = there (sub-mono₂ A B h k)
sub-mono (A ∨ B) here       k = k
sub-mono (A ∨ B) (there h)  k = there (sub-mono₂ A B h k)
sub-mono (○ A)   here       k = k
sub-mono (○ A)   (there h)  k = there (sub-mono A h k)
sub-mono (□ A)   here       k = k
sub-mono (□ A)   (there h)  k = there (sub-mono A h k)

------------------------------------------------------------------------
-- The membership lemmas

module _ (P : Formula) where

  sub-¬ : {A : Formula} -> ¬ A ∈ sub P -> A ∈ sub P
  sub-¬ {A} h = sub-mono P h (there (sub-self A))

  sub-⇒L : {A B : Formula} -> A ⇒ B ∈ sub P -> A ∈ sub P
  sub-⇒L {A} {B} h = sub-mono P h (there (∈-++⁺ˡ (sub A) (sub B) (sub-self A)))

  sub-⇒R : {A B : Formula} -> A ⇒ B ∈ sub P -> B ∈ sub P
  sub-⇒R {A} {B} h = sub-mono P h (there (∈-++⁺ʳ (sub A) (sub B) (sub-self B)))

  sub-∧L : {A B : Formula} -> A ∧ B ∈ sub P -> A ∈ sub P
  sub-∧L {A} {B} h = sub-mono P h (there (∈-++⁺ˡ (sub A) (sub B) (sub-self A)))

  sub-∧R : {A B : Formula} -> A ∧ B ∈ sub P -> B ∈ sub P
  sub-∧R {A} {B} h = sub-mono P h (there (∈-++⁺ʳ (sub A) (sub B) (sub-self B)))

  sub-∨L : {A B : Formula} -> A ∨ B ∈ sub P -> A ∈ sub P
  sub-∨L {A} {B} h = sub-mono P h (there (∈-++⁺ˡ (sub A) (sub B) (sub-self A)))

  sub-∨R : {A B : Formula} -> A ∨ B ∈ sub P -> B ∈ sub P
  sub-∨R {A} {B} h = sub-mono P h (there (∈-++⁺ʳ (sub A) (sub B) (sub-self B)))

  sub-○ : {A : Formula} -> ○ A ∈ sub P -> A ∈ sub P
  sub-○ {A} h = sub-mono P h (there (sub-self A))

  sub-□ : {A : Formula} -> □ A ∈ sub P -> A ∈ sub P
  sub-□ {A} h = sub-mono P h (there (sub-self A))
