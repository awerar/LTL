{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.2-Syntax.Skel -- the propositional skeleton of a formula: its atoms,
-- rows of bits over them, and the decidable tautology test isTaut that the
-- (PC) rule of LTL.2-Syntax.Deriv uses.
--
-- There is one propositional evaluation, Statement's evalSkel: given a
-- reading ρ of the atoms (the var, ○, □ and U formulas), it interprets ⊤, ⊥,
-- ¬, ⇒, ∧ and ∨.
-- Everything else is a choice of ρ.  A row r : Row As holds one bit per atom
-- of As, and readingOf r is the reading it gives; a valuation of
-- LTL.5-States.Valuation is a row over the atoms of P, and isTaut runs over
-- the rows over the atoms of A.
-- evalSkel-cong says two readings that agree on the atoms of P agree on all
-- of sub P, and evalSkel-agree that a reading compositional on the
-- connectives is its own evalSkel.

module LTL.2-Syntax.Skel where

open import LTL.2-Syntax.Formula public
open import LTL.1-Lib.DecEq using (DecEq)
import LTL.Statement as S
open S public using (evalSkel; Tautology)

------------------------------------------------------------------------
-- Rows: one bit per member of a list of formulas, so a row's type says what
-- its bits are about.  The row of bits 1 0 over [ A , B ] is  true ▸ false ▸ ∅ .

infixr 5 _▸_

data Row : List Formula -> Set where
  ∅   : Row []
  _▸_ : {X : Formula} {As : List Formula} -> Bool -> Row As -> Row (X ∷ As)

-- The reading a row gives: X's bit is the one beside its first occurrence
-- in As, or false if X is not among them.  The false case is reached only by
-- assignment (LTL.6-Countermodel.Lasso), at a variable outside P:
-- LTL.Statement's instants and evalSkel's readings are total, so this
-- reading is too.

readingOf : {As : List Formula} -> Row As -> Formula -> Bool
readingOf ∅               X = false
readingOf (_▸_ {B} b bs) X = if B ≡ᶠ X then b else readingOf bs X

-- The formulas a row's bits are about, read off its constructors: As
-- itself (rowAtoms-≡), but found without computing As.

rowAtoms : {As : List Formula} -> Row As -> List Formula
rowAtoms ∅               = []
rowAtoms (_▸_ {X} b bs) = X ∷ rowAtoms bs

rowAtoms-≡ : {As : List Formula} (r : Row As) -> rowAtoms r ≡ As
rowAtoms-≡ ∅               = refl
rowAtoms-≡ (_▸_ {X} b bs) = cong (λ Xs -> X ∷ Xs) (rowAtoms-≡ bs)

-- The row that a reading ρ gives As, and readingOf gives ρ back on As.
-- The first B equal to X is X itself, by ≡ᶠ-sound.

rowOf : (ρ : Formula -> Bool) (As : List Formula) -> Row As
rowOf ρ []       = ∅
rowOf ρ (X ∷ As) = ρ X ▸ rowOf ρ As

readingOf-rowOf : (ρ : Formula -> Bool) (As : List Formula)
             -> ∀[ X ∈ As ] readingOf (rowOf ρ As) X ≡ ρ X
readingOf-rowOf ρ (B ∷ Bs) X m with B ≡ᶠ X in e
readingOf-rowOf ρ (B ∷ Bs) X m         | true  = cong ρ (≡ᶠ-sound B X e)
readingOf-rowOf ρ (B ∷ Bs) X here      | false =
  emptyElim (true≢false (trans (sym (≡ᶠ-refl B)) e))
readingOf-rowOf ρ (B ∷ Bs) X (there m) | false = readingOf-rowOf ρ Bs X m

-- The literals of a row: each member of As, signed by its own bit.  A
-- valuation's characteristic formula (LTL.5-States.State's chi) is their
-- conjunction, so its literals are read off the row, not looked up.

lits : {As : List Formula} -> Row As -> List Formula
lits ∅              = []
lits (_▸_ {X} b r) = lit X b ∷ lits r

-- All the rows over As, the true-headed ones first: the truth table.

rows : (As : List Formula) -> List (Row As)
rows []       = ∅ ∷ []
rows (X ∷ As) = map (λ r -> true ▸ r) (rows As) ++ map (λ r -> false ▸ r) (rows As)

rows-complete : (As : List Formula) (r : Row As) -> r ∈ rows As
rows-complete []       ∅           = here
rows-complete (X ∷ As) (true  ▸ r) =
  ∈-++⁺ˡ (map (λ r -> true ▸ r) (rows As)) (map (λ r -> false ▸ r) (rows As))
         (∈-map⁺ (λ r -> true ▸ r) (rows-complete As r))
rows-complete (X ∷ As) (false ▸ r) =
  ∈-++⁺ʳ (map (λ r -> true ▸ r) (rows As)) (map (λ r -> false ▸ r) (rows As))
         (∈-map⁺ (λ r -> false ▸ r) (rows-complete As r))

-- Rows have decidable equality, bit by bit: rowEq, which makes a valuation
-- of LTL.5-States.Valuation a node of the graph layer.

private
  sameRow : {As : List Formula} -> Row As -> Row As -> Bool
  sameRow ∅       ∅       = true
  sameRow (b ▸ v) (c ▸ w) = (b ⇔ᵇ c) ∧ᵇ sameRow v w

  sameRow-refl : {As : List Formula} (v : Row As) -> sameRow v v ≡ true
  sameRow-refl ∅           = refl
  sameRow-refl (true  ▸ v) = sameRow-refl v
  sameRow-refl (false ▸ v) = sameRow-refl v

  sameRow-sound : {As : List Formula} (v w : Row As) -> sameRow v w ≡ true -> v ≡ w
  sameRow-sound ∅       ∅       e = refl
  sameRow-sound (b ▸ v) (c ▸ w) e
    with ⇔ᵇ-sound b c (∧ᵇ-trueˡ (b ⇔ᵇ c) (sameRow v w) e)
       | sameRow-sound v w (∧ᵇ-trueʳ (b ⇔ᵇ c) (sameRow v w) e)
  ... | refl | refl = refl

rowEq : (As : List Formula) -> DecEq (Row As)
rowEq As = record { _≡ᵛ_    = sameRow
                  ; ≡ᵛ-sound = sameRow-sound
                  ; ≡ᵛ-refl  = sameRow-refl }

------------------------------------------------------------------------
-- A list of formulas without repetition, keeping first occurrences.  sub P
-- repeats formulas; nub gives the set it stands for.

nub : List Formula -> List Formula
nub []       = []
nub (A ∷ As) = A ∷ filter (λ B -> ¬ᵇ (A ≡ᶠ B)) (nub As)

∈-nub⁺ : (As : List Formula) -> ∀ⁱ[ X ∈ As ] X ∈ nub As
∈-nub⁺ []       ()
∈-nub⁺ (A ∷ As) here = here
∈-nub⁺ (A ∷ As) {X} (there m) with A ≡ᶠ X in e
... | true  = subst (λ Y -> Y ∈ nub (A ∷ As)) (≡ᶠ-sound A X e) here
... | false = there (∈-filter⁺ (λ B -> ¬ᵇ (A ≡ᶠ B)) (nub As)
                               (∈-nub⁺ As m) (cong ¬ᵇ_ e))

nub-sub : (As : List Formula) -> ∀ⁱ[ X ∈ nub As ] X ∈ As
nub-sub []       ()
nub-sub (A ∷ As) here      = here
nub-sub (A ∷ As) (there m) =
  there (nub-sub As (∈-filter⁻ (λ B -> ¬ᵇ (A ≡ᶠ B)) (nub As) m))

------------------------------------------------------------------------
-- The atoms of a formula: the var, ○, □ and U formulas in sub B, each once (a
-- repeated atom would double the truth table).  They include the atoms
-- nested under ○, □ and U: a valuation of LTL.5-States.Valuation has a bit for
-- each, and reads every other subformula of P off them.

isAtom : Formula -> Bool
isAtom (var n) = true
isAtom ⊤       = false
isAtom ⊥       = false
isAtom (¬ A)   = false
isAtom (A ⇒ B) = false
isAtom (A ⇔ B) = false
isAtom (A ∧ B) = false
isAtom (A ∨ B) = false
isAtom (○ A)   = true
isAtom (□ A)   = true
isAtom (A U B) = true

atoms : Formula -> List Formula
atoms B = filter isAtom (nub (sub B))

∈-atoms⁺ : (B : Formula) -> ∀[ A ∈ sub B ] (isAtom A ≡ true -> A ∈ atoms B)
∈-atoms⁺ B A m e = ∈-filter⁺ isAtom (nub (sub B)) (∈-nub⁺ (sub B) m) e

atomSub : (B : Formula) -> ∀ⁱ[ A ∈ atoms B ] A ∈ sub B
atomSub B m = nub-sub (sub B) (∈-filter⁻ isAtom (nub (sub B)) m)

atomIsAtom : (B : Formula) -> ∀ⁱ[ A ∈ atoms B ] isAtom A ≡ true
atomIsAtom B {A} m = filter-prop isAtom (nub (sub B)) A m

------------------------------------------------------------------------
-- The arguments of the □- and ○-formulas.  □Arg X is [ A ] when X is
-- □ A and [] otherwise, so concatMap □Arg over a list collects the A with
-- □ A in it: LTL.5-States.State's boxes, read at the atoms of P so
-- each is listed once.  ○Arg is the same at ○, for the arguments (T1) is
-- imposed at.  The inversion lemmas are by pattern matching.

□Arg : Formula -> List Formula
□Arg (var n) = []
□Arg ⊤       = []
□Arg ⊥       = []
□Arg (¬ A)   = []
□Arg (A ⇒ B) = []
□Arg (A ⇔ B) = []
□Arg (A ∧ B) = []
□Arg (A ∨ B) = []
□Arg (○ A)   = []
□Arg (□ A)   = A ∷ []
□Arg (A U B) = []

□Arg-inv : (X : Formula) -> ∀ⁱ[ A ∈ □Arg X ] X ≡ □ A
□Arg-inv (var n) ()
□Arg-inv ⊤       ()
□Arg-inv ⊥       ()
□Arg-inv (¬ B)   ()
□Arg-inv (B ⇒ C) ()
□Arg-inv (B ⇔ C) ()
□Arg-inv (B ∧ C) ()
□Arg-inv (B ∨ C) ()
□Arg-inv (○ B)   ()
□Arg-inv (□ B)   here       = refl
□Arg-inv (□ B)   (there ())
□Arg-inv (B U C) ()

○Arg : Formula -> List Formula
○Arg (var n) = []
○Arg ⊤       = []
○Arg ⊥       = []
○Arg (¬ A)   = []
○Arg (A ⇒ B) = []
○Arg (A ⇔ B) = []
○Arg (A ∧ B) = []
○Arg (A ∨ B) = []
○Arg (○ A)   = A ∷ []
○Arg (□ A)   = []
○Arg (A U B) = []

○Arg-inv : (X : Formula) -> ∀ⁱ[ A ∈ ○Arg X ] X ≡ ○ A
○Arg-inv (var n) ()
○Arg-inv ⊤       ()
○Arg-inv ⊥       ()
○Arg-inv (¬ B)   ()
○Arg-inv (B ⇒ C) ()
○Arg-inv (B ⇔ C) ()
○Arg-inv (B ∧ C) ()
○Arg-inv (B ∨ C) ()
○Arg-inv (○ B)   here       = refl
○Arg-inv (○ B)   (there ())
○Arg-inv (□ B)   ()
○Arg-inv (B U C) ()

-- The arguments of the U-formulas, as pairs: UArg (A U B) is [ (A , B) ],
-- collected into LTL.5-States.State's untils the same way.

UArg : Formula -> List (Formula × Formula)
UArg (var n) = []
UArg ⊤       = []
UArg ⊥       = []
UArg (¬ A)   = []
UArg (A ⇒ B) = []
UArg (A ⇔ B) = []
UArg (A ∧ B) = []
UArg (A ∨ B) = []
UArg (○ A)   = []
UArg (□ A)   = []
UArg (A U B) = (A , B) ∷ []

UArg-inv : (X : Formula) {A B : Formula} -> (A , B) ∈ UArg X -> X ≡ A U B
UArg-inv (var n) ()
UArg-inv ⊤       ()
UArg-inv ⊥       ()
UArg-inv (¬ C)   ()
UArg-inv (C ⇒ D) ()
UArg-inv (C ⇔ D) ()
UArg-inv (C ∧ D) ()
UArg-inv (C ∨ D) ()
UArg-inv (○ C)   ()
UArg-inv (□ C)   ()
UArg-inv (C U D) here       = refl
UArg-inv (C U D) (there ())

------------------------------------------------------------------------
-- The skeleton evaluation is evalSkel (LTL.Statement): ρ reads the atoms,
-- ⊤ and ⊥ are true and false, and ¬, ⇒, ⇔, ∧ and ∨ are ¬ᵇ, ⇒ᵇ, ⇔ᵇ, ∧ᵇ and ∨ᵇ.  At
-- an atom it is ρ itself.

evalSkel-atom : (ρ : Formula -> Bool) (X : Formula) -> isAtom X ≡ true
             -> evalSkel ρ X ≡ ρ X
evalSkel-atom ρ (var n) e  = refl
evalSkel-atom ρ ⊤       ()
evalSkel-atom ρ ⊥       ()
evalSkel-atom ρ (¬ A)   ()
evalSkel-atom ρ (A ⇒ B) ()
evalSkel-atom ρ (A ⇔ B) ()
evalSkel-atom ρ (A ∧ B) ()
evalSkel-atom ρ (A ∨ B) ()
evalSkel-atom ρ (○ A)   e  = refl
evalSkel-atom ρ (□ A)   e  = refl
evalSkel-atom ρ (A U B) e  = refl

-- Two readings that agree on the atoms of P read every subformula of P alike.

module _ (ρ ρ' : Formula -> Bool) (P : Formula)
         (at : ∀[ X ∈ atoms P ] ρ X ≡ ρ' X) where

  evalSkel-cong : ∀[ A ∈ sub P ] evalSkel ρ A ≡ evalSkel ρ' A
  evalSkel-cong (var n) m = at (var n) (∈-atoms⁺ P (var n) m refl)
  evalSkel-cong (○ A)   m = at (○ A) (∈-atoms⁺ P (○ A) m refl)
  evalSkel-cong (□ A)   m = at (□ A) (∈-atoms⁺ P (□ A) m refl)
  evalSkel-cong (A U B) m = at (A U B) (∈-atoms⁺ P (A U B) m refl)
  evalSkel-cong ⊤       m = refl
  evalSkel-cong ⊥       m = refl
  evalSkel-cong (¬ A)   m = cong ¬ᵇ_ (evalSkel-cong A (sub-¬ P m))
  evalSkel-cong (A ⇒ B) m =
    cong₂ _⇒ᵇ_ (evalSkel-cong A (sub-⇒ˡ P m)) (evalSkel-cong B (sub-⇒ʳ P m))
  evalSkel-cong (A ⇔ B) m =
    cong₂ _⇔ᵇ_ (evalSkel-cong A (sub-⇔ˡ P m)) (evalSkel-cong B (sub-⇔ʳ P m))
  evalSkel-cong (A ∧ B) m =
    cong₂ _∧ᵇ_ (evalSkel-cong A (sub-∧ˡ P m)) (evalSkel-cong B (sub-∧ʳ P m))
  evalSkel-cong (A ∨ B) m =
    cong₂ _∨ᵇ_ (evalSkel-cong A (sub-∨ˡ P m)) (evalSkel-cong B (sub-∨ʳ P m))

-- So the row of ρ over P's atoms reads sub P as ρ does.

rowOf-reads : (ρ : Formula -> Bool) (P : Formula)
           -> ∀[ A ∈ sub P ] evalSkel (readingOf (rowOf ρ (atoms P))) A ≡ evalSkel ρ A
rowOf-reads ρ P =
  evalSkel-cong (readingOf (rowOf ρ (atoms P))) ρ P (readingOf-rowOf ρ (atoms P))

-- A reading f that is compositional on the connectives is evalSkel of
-- itself.

module _ (f : Formula -> Bool)
         (ft : f ⊤ ≡ true) (ff : f ⊥ ≡ false)
         (fn : (X : Formula) -> f (¬ X) ≡ ¬ᵇ f X)
         (fi : (X Y : Formula) -> f (X ⇒ Y) ≡ f X ⇒ᵇ f Y)
         (fe : (X Y : Formula) -> f (X ⇔ Y) ≡ f X ⇔ᵇ f Y)
         (fa : (X Y : Formula) -> f (X ∧ Y) ≡ f X ∧ᵇ f Y)
         (fo : (X Y : Formula) -> f (X ∨ Y) ≡ f X ∨ᵇ f Y) where

  evalSkel-agree : (A : Formula) -> evalSkel f A ≡ f A
  evalSkel-agree (var x) = refl
  evalSkel-agree ⊤       = sym ft
  evalSkel-agree ⊥       = sym ff
  evalSkel-agree (¬ A)   = trans (cong ¬ᵇ_ (evalSkel-agree A)) (sym (fn A))
  evalSkel-agree (A ⇒ B) =
    trans (cong₂ _⇒ᵇ_ (evalSkel-agree A) (evalSkel-agree B)) (sym (fi A B))
  evalSkel-agree (A ⇔ B) =
    trans (cong₂ _⇔ᵇ_ (evalSkel-agree A) (evalSkel-agree B)) (sym (fe A B))
  evalSkel-agree (A ∧ B) =
    trans (cong₂ _∧ᵇ_ (evalSkel-agree A) (evalSkel-agree B)) (sym (fa A B))
  evalSkel-agree (A ∨ B) =
    trans (cong₂ _∨ᵇ_ (evalSkel-agree A) (evalSkel-agree B)) (sym (fo A B))
  evalSkel-agree (○ A)   = refl
  evalSkel-agree (□ A)   = refl
  evalSkel-agree (A U B) = refl

------------------------------------------------------------------------
-- (PC), as a decidable condition on A alone: A is true in every row of the
-- truth table over its atoms.  It implies Statement's Tautology: every
-- reading ρ is, on sub A, the row of ρ (rowOf-reads).  The schemes of
-- LTL.3-Rules.Prop are checked by it, with refl.

isTaut : Formula -> Bool
isTaut A = all (λ r -> evalSkel (readingOf r) A) (rows (atoms A))

isTaut-sound : (A : Formula) -> isTaut A ≡ true -> Tautology A
isTaut-sound A e ρ =
  trans (sym (rowOf-reads ρ A A (sub-self A)))
        (all-true (λ r -> evalSkel (readingOf r) A) (rows (atoms A)) e
                  (rowOf ρ (atoms A)) (rows-complete (atoms A) (rowOf ρ (atoms A))))

------------------------------------------------------------------------
-- Schemes.  A scheme is a formula over the variables var 0, var 1, ...,
-- and instantiate σ S puts the i-th formula of σ for var i.  An instance of
-- a tautology is a tautology: read by ρ, it is the scheme read by ρ after
-- instantiation.  So one isTaut check of a small scheme covers all its
-- instances (pcScheme, LTL.2-Syntax.Deriv).

instantiate : List Formula -> Formula -> Formula
instantiate σ (var n) = nth σ n (var n)
instantiate σ ⊤       = ⊤
instantiate σ ⊥       = ⊥
instantiate σ (¬ A)   = ¬ instantiate σ A
instantiate σ (A ⇒ B) = instantiate σ A ⇒ instantiate σ B
instantiate σ (A ⇔ B) = instantiate σ A ⇔ instantiate σ B
instantiate σ (A ∧ B) = instantiate σ A ∧ instantiate σ B
instantiate σ (A ∨ B) = instantiate σ A ∨ instantiate σ B
instantiate σ (○ A)   = ○ instantiate σ A
instantiate σ (□ A)   = □ instantiate σ A
instantiate σ (A U B) = instantiate σ A U instantiate σ B

evalSkel-instantiate : (ρ : Formula -> Bool) (σ : List Formula) (A : Formula)
                    -> evalSkel ρ (instantiate σ A)
                     ≡ evalSkel (λ X -> evalSkel ρ (instantiate σ X)) A
evalSkel-instantiate ρ σ (var n) = refl
evalSkel-instantiate ρ σ ⊤       = refl
evalSkel-instantiate ρ σ ⊥       = refl
evalSkel-instantiate ρ σ (¬ A)   = cong ¬ᵇ_ (evalSkel-instantiate ρ σ A)
evalSkel-instantiate ρ σ (A ⇒ B) =
  cong₂ _⇒ᵇ_ (evalSkel-instantiate ρ σ A) (evalSkel-instantiate ρ σ B)
evalSkel-instantiate ρ σ (A ⇔ B) =
  cong₂ _⇔ᵇ_ (evalSkel-instantiate ρ σ A) (evalSkel-instantiate ρ σ B)
evalSkel-instantiate ρ σ (A ∧ B) =
  cong₂ _∧ᵇ_ (evalSkel-instantiate ρ σ A) (evalSkel-instantiate ρ σ B)
evalSkel-instantiate ρ σ (A ∨ B) =
  cong₂ _∨ᵇ_ (evalSkel-instantiate ρ σ A) (evalSkel-instantiate ρ σ B)
evalSkel-instantiate ρ σ (○ A)   = refl
evalSkel-instantiate ρ σ (□ A)   = refl
evalSkel-instantiate ρ σ (A U B) = refl

instantiate-taut : (σ : List Formula) (A : Formula)
                -> Tautology A -> Tautology (instantiate σ A)
instantiate-taut σ A t ρ = trans (evalSkel-instantiate ρ σ A) (t _)
