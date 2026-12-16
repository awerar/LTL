{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.2-Syntax.Formula -- formulas: variables (var n), the constants ⊤ and
-- ⊥, the connectives ¬, ⇒, ⇔, ∧ and ∨, next ○, always □ and until U, all
-- LTL.Statement's;
-- ◇ is an abbreviation, and ⋀ and ⋁ are ∧ and ∨ over a list.
-- Implication is ⇒ because Agda reserves →.
--
-- Also decidable equality ≡ᶠ, proved sound and reflexive once here; nub and
-- readingOf (LTL.2-Syntax.Skel), which looks an atom's bit up by formula,
-- rely on it.  And the subformula list sub P, with its
-- membership lemmas (sub-self, sub-¬, sub-⇒ˡ, ...).

module LTL.2-Syntax.Formula where

open import LTL.1-Lib.Prelude public

------------------------------------------------------------------------
-- Formulas
--
-- The datatype is LTL.Statement's, so the procedure runs on exactly the formulas
-- the trusted statement talks about.
-- The prefix operators bind tightest, then U, ∧, ∨, ⇒ and ⇔, so
-- □ A ⇒ A ∧ ○ □ A  is  (□ A) ⇒ (A ∧ (○ (□ A))), and  p U q ⇒ ◇ q  is
-- (p U q) ⇒ (◇ q).

open import LTL.Statement public
  using (Formula; var; ⊤; ⊥; ¬_; _⇒_; _⇔_; _∧_; _∨_; ○_; □_; _U_)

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
-- A formula is encoded as a tree whose nodes carry the constructor's tag,
-- a variable's number (zero elsewhere) and the arguments (leaf where there
-- are none).  Equality is decided once, on trees, and decode inverts encode,
-- so encode is injective: ≡ᶠ and its proofs match on the constructors only
-- in encode and decode-encode.

private
  data Tree : Set where
    leaf : Tree
    node : Nat -> Nat -> Tree -> Tree -> Tree

  encode : Formula -> Tree
  encode (var n) = node 0 n leaf leaf
  encode ⊤       = node 1 0 leaf leaf
  encode ⊥       = node 2 0 leaf leaf
  encode (¬ A)   = node 3 0 (encode A) leaf
  encode (A ⇒ B) = node 4 0 (encode A) (encode B)
  encode (A ⇔ B) = node 5 0 (encode A) (encode B)
  encode (A ∧ B) = node 6 0 (encode A) (encode B)
  encode (A ∨ B) = node 7 0 (encode A) (encode B)
  encode (○ A)   = node 8 0 (encode A) leaf
  encode (□ A)   = node 9 0 (encode A) leaf
  encode (A U B) = node 10 0 (encode A) (encode B)

  -- The first and last clauses, no formula's code, are never used.  Exact
  -- splitting rules out a catch-all, so "a tag of 11 or more" is spelled out.

  decode : Tree -> Formula
  decode leaf           = ⊤
  decode (node 0 n l r) = var n
  decode (node 1 n l r) = ⊤
  decode (node 2 n l r) = ⊥
  decode (node 3 n l r) = ¬ decode l
  decode (node 4 n l r) = decode l ⇒ decode r
  decode (node 5 n l r) = decode l ⇔ decode r
  decode (node 6 n l r) = decode l ∧ decode r
  decode (node 7 n l r) = decode l ∨ decode r
  decode (node 8 n l r) = ○ decode l
  decode (node 9 n l r) = □ decode l
  decode (node 10 n l r) = decode l U decode r
  decode (node (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _))))))))))) n l r) = ⊤

  decode-encode : (A : Formula) -> decode (encode A) ≡ A
  decode-encode (var n) = refl
  decode-encode ⊤       = refl
  decode-encode ⊥       = refl
  decode-encode (¬ A)   = cong ¬_ (decode-encode A)
  decode-encode (A ⇒ B) = cong₂ _⇒_ (decode-encode A) (decode-encode B)
  decode-encode (A ⇔ B) = cong₂ _⇔_ (decode-encode A) (decode-encode B)
  decode-encode (A ∧ B) = cong₂ _∧_ (decode-encode A) (decode-encode B)
  decode-encode (A ∨ B) = cong₂ _∨_ (decode-encode A) (decode-encode B)
  decode-encode (○ A)   = cong ○_ (decode-encode A)
  decode-encode (□ A)   = cong □_ (decode-encode A)
  decode-encode (A U B) = cong₂ _U_ (decode-encode A) (decode-encode B)

  infix 4.5 _≡ᵗ_

  _≡ᵗ_ : Tree -> Tree -> Bool
  leaf         ≡ᵗ leaf             = true
  leaf         ≡ᵗ node k' n' l' r' = false
  node k n l r ≡ᵗ leaf             = false
  node k n l r ≡ᵗ node k' n' l' r' =
    (k ≡ⁿ k') ∧ᵇ (n ≡ⁿ n') ∧ᵇ (l ≡ᵗ l') ∧ᵇ (r ≡ᵗ r')

  ≡ᵗ-refl : (t : Tree) -> t ≡ᵗ t ≡ true
  ≡ᵗ-refl leaf           = refl
  ≡ᵗ-refl (node k n l r) =
    ∧ᵇ-intro _ _ (≡ⁿ-refl k) (∧ᵇ-intro _ _ (≡ⁿ-refl n)
                                (∧ᵇ-intro _ _ (≡ᵗ-refl l) (≡ᵗ-refl r)))

  node-≡ : {k k' n n' : Nat} {l l' r r' : Tree}
        -> k ≡ k' -> n ≡ n' -> l ≡ l' -> r ≡ r' -> node k n l r ≡ node k' n' l' r'
  node-≡ refl refl refl refl = refl

  ≡ᵗ-sound : (s t : Tree) -> s ≡ᵗ t ≡ true -> s ≡ t
  ≡ᵗ-sound leaf           leaf               p = refl
  ≡ᵗ-sound leaf           (node k' n' l' r') ()
  ≡ᵗ-sound (node k n l r) leaf               ()
  ≡ᵗ-sound (node k n l r) (node k' n' l' r') p
    with ∧ᵇ-split _ _ p
  ... | ek , p1 with ∧ᵇ-split _ _ p1
  ... | en , p2 with ∧ᵇ-split _ _ p2
  ... | el , er =
    node-≡ (≡ⁿ-sound k k' ek) (≡ⁿ-sound n n' en) (≡ᵗ-sound l l' el) (≡ᵗ-sound r r' er)

infix 4.5 _≡ᶠ_

_≡ᶠ_ : Formula -> Formula -> Bool
A ≡ᶠ B = encode A ≡ᵗ encode B

≡ᶠ-refl : (A : Formula) -> A ≡ᶠ A ≡ true
≡ᶠ-refl A = ≡ᵗ-refl (encode A)

≡ᶠ-sound : (A B : Formula) -> A ≡ᶠ B ≡ true -> A ≡ B
≡ᶠ-sound A B p =
  trans (sym (decode-encode A))
        (trans (cong decode (≡ᵗ-sound (encode A) (encode B) p)) (decode-encode B))

------------------------------------------------------------------------
-- Subformulas
--
-- sub P by plain structural recursion (no closure operation; it may contain
-- duplicates).  The membership lemmas all follow from sub-self and the
-- transitivity lemma sub-trans.  ˡ and ʳ name the left and right argument.

sub : Formula -> List Formula
sub (var n) = var n ∷ []
sub ⊤       = ⊤ ∷ []
sub ⊥       = ⊥ ∷ []
sub (¬ A)   = ¬ A ∷ sub A
sub (A ⇒ B) = A ⇒ B ∷ sub A ++ sub B
sub (A ⇔ B) = A ⇔ B ∷ sub A ++ sub B
sub (A ∧ B) = A ∧ B ∷ sub A ++ sub B
sub (A ∨ B) = A ∨ B ∷ sub A ++ sub B
sub (○ A)   = ○ A ∷ sub A
sub (□ A)   = □ A ∷ sub A
sub (A U B) = A U B ∷ sub A ++ sub B

------------------------------------------------------------------------
-- sub P always begins with P

sub-self : (A : Formula) -> A ∈ sub A
sub-self (var n) = here
sub-self ⊤       = here
sub-self ⊥       = here
sub-self (¬ A)   = here
sub-self (A ⇒ B) = here
sub-self (A ⇔ B) = here
sub-self (A ∧ B) = here
sub-self (A ∨ B) = here
sub-self (○ A)   = here
sub-self (□ A)   = here
sub-self (A U B) = here

------------------------------------------------------------------------
-- Transitivity: sub is closed under passing to subformulas of its members.
-- The here cases are all  k  itself, since there Q is P.

sub-trans : (P : Formula) -> ∀ⁱ[ Q ∈ sub P ] ∀ⁱ[ X ∈ sub Q ] X ∈ sub P

-- a binary connective: sub of each argument sits inside the tail

private
  sub-trans₂ : (A B : Formula) {X Q : Formula} -> Q ∈ sub A ++ sub B -> X ∈ sub Q
            -> X ∈ sub A ++ sub B
  sub-trans₂ A B h k =
    [ (λ h1 -> ∈-++⁺ˡ (sub A) (sub B) (sub-trans A h1 k))
    , (λ h2 -> ∈-++⁺ʳ (sub A) (sub B) (sub-trans B h2 k))
    ] (∈-++⁻ (sub A) (sub B) h)

sub-trans (var n) here       k = k
sub-trans (var n) (there ()) k
sub-trans ⊤       here       k = k
sub-trans ⊤       (there ()) k
sub-trans ⊥       here       k = k
sub-trans ⊥       (there ()) k
sub-trans (¬ A)   here       k = k
sub-trans (¬ A)   (there h)  k = there (sub-trans A h k)
sub-trans (A ⇒ B) here       k = k
sub-trans (A ⇒ B) (there h)  k = there (sub-trans₂ A B h k)
sub-trans (A ⇔ B) here       k = k
sub-trans (A ⇔ B) (there h)  k = there (sub-trans₂ A B h k)
sub-trans (A ∧ B) here       k = k
sub-trans (A ∧ B) (there h)  k = there (sub-trans₂ A B h k)
sub-trans (A ∨ B) here       k = k
sub-trans (A ∨ B) (there h)  k = there (sub-trans₂ A B h k)
sub-trans (○ A)   here       k = k
sub-trans (○ A)   (there h)  k = there (sub-trans A h k)
sub-trans (□ A)   here       k = k
sub-trans (□ A)   (there h)  k = there (sub-trans A h k)
sub-trans (A U B) here       k = k
sub-trans (A U B) (there h)  k = there (sub-trans₂ A B h k)

------------------------------------------------------------------------
-- The membership lemmas

module _ (P : Formula) where

  sub-¬ : {A : Formula} -> ¬ A ∈ sub P -> A ∈ sub P
  sub-¬ {A} h = sub-trans P h (there (sub-self A))

  sub-⇒ˡ : {A B : Formula} -> A ⇒ B ∈ sub P -> A ∈ sub P
  sub-⇒ˡ {A} {B} h = sub-trans P h (there (∈-++⁺ˡ (sub A) (sub B) (sub-self A)))

  sub-⇒ʳ : {A B : Formula} -> A ⇒ B ∈ sub P -> B ∈ sub P
  sub-⇒ʳ {A} {B} h = sub-trans P h (there (∈-++⁺ʳ (sub A) (sub B) (sub-self B)))

  sub-⇔ˡ : {A B : Formula} -> A ⇔ B ∈ sub P -> A ∈ sub P
  sub-⇔ˡ {A} {B} h = sub-trans P h (there (∈-++⁺ˡ (sub A) (sub B) (sub-self A)))

  sub-⇔ʳ : {A B : Formula} -> A ⇔ B ∈ sub P -> B ∈ sub P
  sub-⇔ʳ {A} {B} h = sub-trans P h (there (∈-++⁺ʳ (sub A) (sub B) (sub-self B)))

  sub-∧ˡ : {A B : Formula} -> A ∧ B ∈ sub P -> A ∈ sub P
  sub-∧ˡ {A} {B} h = sub-trans P h (there (∈-++⁺ˡ (sub A) (sub B) (sub-self A)))

  sub-∧ʳ : {A B : Formula} -> A ∧ B ∈ sub P -> B ∈ sub P
  sub-∧ʳ {A} {B} h = sub-trans P h (there (∈-++⁺ʳ (sub A) (sub B) (sub-self B)))

  sub-∨ˡ : {A B : Formula} -> A ∨ B ∈ sub P -> A ∈ sub P
  sub-∨ˡ {A} {B} h = sub-trans P h (there (∈-++⁺ˡ (sub A) (sub B) (sub-self A)))

  sub-∨ʳ : {A B : Formula} -> A ∨ B ∈ sub P -> B ∈ sub P
  sub-∨ʳ {A} {B} h = sub-trans P h (there (∈-++⁺ʳ (sub A) (sub B) (sub-self B)))

  sub-○ : {A : Formula} -> ○ A ∈ sub P -> A ∈ sub P
  sub-○ {A} h = sub-trans P h (there (sub-self A))

  sub-□ : {A : Formula} -> □ A ∈ sub P -> A ∈ sub P
  sub-□ {A} h = sub-trans P h (there (sub-self A))

  sub-Uˡ : {A B : Formula} -> A U B ∈ sub P -> A ∈ sub P
  sub-Uˡ {A} {B} h = sub-trans P h (there (∈-++⁺ˡ (sub A) (sub B) (sub-self A)))

  sub-Uʳ : {A B : Formula} -> A U B ∈ sub P -> B ∈ sub P
  sub-Uʳ {A} {B} h = sub-trans P h (there (∈-++⁺ʳ (sub A) (sub B) (sub-self B)))
