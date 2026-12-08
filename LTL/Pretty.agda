{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.Pretty -- the procedure's answers as readable text.
--
--   renderDeriv d    a numbered Hilbert-style proof: each line an axiom
--                    instance, or obtained from earlier lines cited by
--                    number by MP, Gen, or PC (a tautological consequence
--                    of the lines cited).  A formula already proved is cited
--                    again, not proved twice, and only the lines the
--                    conclusion rests on are printed.
--   renderTree n d   the derivation tree, indented, to depth n.
--   renderCM Q c     the lasso countermodel: the variables true at each time
--                    point of the prefix and of the loop.
--
--   prove Q          renders decide Q.  A proof is laid out in the parts of
--                    LTL.8-Procedures.Outline under headings, after a plan
--                    of the certificate's removals; transition facts with
--                    longer derivations are lemmas, derived in an appendix.
--   proveFlat Q      the same derivation as one list, in derivation order.
--   proveLines Q     prove Q as one String per line.
--
-- Both name the characteristic formula of each state χᵢ and each set of
-- states (a disjunction of them) βⱼ, and print an axiom instance that one
-- line cites inside that line, as  PC 4, K○, Exp .
--   proveTree n Q    the tree view of decide Q.
--
-- Formulas are printed with the fixities of LTL.2-Syntax.Formula and minimal
-- parentheses.  The abbreviations ⇔ and ◇ are put back; showFormulaRaw
-- leaves them unfolded.
-- Variables are p q r s t, then x5, x6, ...
--
-- To read the output: C-u C-u C-c C-n  prove (□ var 0 ⇒ var 0)  prints the
-- string raw (show is the identity on String, which is all that mode needs).  Over
-- --interaction-json, plain C-c C-n on  proveLines Q  shows one line per row.
-- tools/show-proof does the same from a terminal.  Nothing else in the
-- development depends on this module.

module LTL.Pretty where

open import LTL.8-Procedures.Everything public
open import LTL.8-Procedures.Outline
open import Agda.Builtin.String public using (String)
open import Agda.Builtin.String
  using (primStringAppend; primShowNat; primStringToList; primStringFromList)
open import Agda.Builtin.Char using (primCharToNat; primNatToChar)

------------------------------------------------------------------------
-- Strings and numbers

infixr 5 _<>_

_<>_ : String -> String -> String
_<>_ = primStringAppend

-- C-u C-u C-c C-n wraps its input as  show (...)
show : String -> String
show s = s

showNat : Nat -> String
showNat = primShowNat

strLen : String -> Nat
strLen s = length (primStringToList s)

-- n in subscript digits: ₀ is 8272 code points after 0.
subscript : Nat -> String
subscript n =
  primStringFromList
    (map (λ c -> primNatToChar (primCharToNat c + 8272)) (primStringToList (showNat n)))

infix  4.5 _≤ⁿ_
infixl 6   _⊔_

_≤ⁿ_ : Nat -> Nat -> Bool
zero  ≤ⁿ m     = true
suc n ≤ⁿ zero  = false
suc n ≤ⁿ suc m = n ≤ⁿ m

_⊔_ : Nat -> Nat -> Nat
n ⊔ m = if n ≤ⁿ m then m else n

spaces : Nat -> String
spaces zero    = ""
spaces (suc n) = " " <> spaces n

padL padR : Nat -> String -> String
padL w s = spaces (w ∸ strLen s) <> s
padR w s = s <> spaces (w ∸ strLen s)

concatS : List String -> String
concatS []        = ""
concatS (s ∷ ss) = s <> concatS ss

-- the lines, each followed by a line break
unlines : List String -> String
unlines []        = ""
unlines (s ∷ ss) = s <> "\n" <> unlines ss

commaSep : List String -> String
commaSep []           = ""
commaSep (s ∷ [])     = s
commaSep (s ∷ t ∷ ss) = s <> ", " <> commaSep (t ∷ ss)

------------------------------------------------------------------------
-- Formulas
--
-- fm c A prints A in a context of precedence c, parenthesising A when its own
-- precedence is below c: prefix operators 30, U 25, ∧ 22, ∨ 21, ⇒ 20 (all
-- right associative), ⇔ 19.  The helpers take the formula already split, so every
-- recursive call is on a subterm.

showVar : Nat -> String
showVar zero                         = "p"
showVar (suc zero)                   = "q"
showVar (suc (suc zero))             = "r"
showVar (suc (suc (suc zero)))       = "s"
showVar (suc (suc (suc (suc zero)))) = "t"
showVar (suc (suc (suc (suc (suc n))))) =
  "x" <> showNat (suc (suc (suc (suc (suc n)))))

paren : Nat -> Nat -> String -> String
paren c prec s = if c ≤ⁿ prec then s else ("(" <> s <> ")")

notS : Nat -> String -> String
notS c s = paren c 30 ("¬ " <> s)

impS : Nat -> String -> String -> String
impS c a b = paren c 20 (a <> " ⇒ " <> b)

andS : Nat -> String -> String -> String
andS c a b = paren c 22 (a <> " ∧ " <> b)

orS : Nat -> String -> String -> String
orS c a b = paren c 21 (a <> " ∨ " <> b)

untilS : Nat -> String -> String -> String
untilS c a b = paren c 25 (a <> " U " <> b)

-- The signs of a conjunction's conjuncts, along its right spine: two
-- characteristic formulas of different states differ in one, so comparing
-- them first leaves at most one full comparison (≡ᶠ) per lookup.
negated : Formula -> Bool
negated (var n) = false
negated ⊤       = false
negated ⊥       = false
negated (¬ A)   = true
negated (A ⇒ B) = false
negated (A ∧ B) = false
negated (A ∨ B) = false
negated (○ A)   = false
negated (□ A)   = false
negated (A U B) = false

signs : Formula -> List Bool
signs (A ∧ B) = negated A ∷ signs B
signs (var n) = negated (var n) ∷ []
signs ⊤       = negated ⊤ ∷ []
signs ⊥       = negated ⊥ ∷ []
signs (¬ A)   = negated (¬ A) ∷ []
signs (A ⇒ B) = negated (A ⇒ B) ∷ []
signs (A ∨ B) = negated (A ∨ B) ∷ []
signs (○ A)   = negated (○ A) ∷ []
signs (□ A)   = negated (□ A) ∷ []
signs (A U B) = negated (A U B) ∷ []

sameBits : List Bool -> List Bool -> Bool
sameBits []       []       = true
sameBits []       (c ∷ cs) = false
sameBits (b ∷ bs) []       = false
sameBits (b ∷ bs) (c ∷ cs) = (b ⇔ᵇ c) ∧ᵇ sameBits bs cs

-- The 1-based position of A among the formulas Xs, or 0 if it is not one.
position : Formula -> Nat -> List Formula -> Nat
position A i Xs = positionSigned (signs A) i Xs
  where
    positionSigned : List Bool -> Nat -> List Formula -> Nat
    positionSigned sA i []       = zero
    positionSigned sA i (X ∷ Xs) =
      if sameBits sA (signs X) ∧ᵇ (A ≡ᶠ X) then i else positionSigned sA (suc i) Xs

-- A name a printed formula may get: χᵢ for a state's characteristic
-- formula, βⱼ for a disjunction of them, that is a set of states.
data NameRef : Set where
  noName   : NameRef
  chiName  : Nat -> NameRef
  betaName : Nat -> NameRef

-- The printer, with the conjunctions ns printed by name, the i-th as χᵢ, and
-- the disjunctions bs, the j-th as βⱼ.  A characteristic formula with one
-- literal is no conjunction, so it keeps its text.

module Named (ns bs : List Formula) where

  refOf : (Nat -> NameRef) -> Nat -> NameRef
  refOf k zero    = noName
  refOf k (suc i) = k (suc i)

  nameOf : Formula -> NameRef
  nameOf (var n) = noName
  nameOf ⊤       = noName
  nameOf ⊥       = noName
  nameOf (¬ A)   = noName
  nameOf (A ⇒ B) = noName
  nameOf (A ∧ B) = refOf chiName (position (A ∧ B) 1 ns)
  nameOf (A ∨ B) = refOf betaName (position (A ∨ B) 1 bs)
  nameOf (○ A)   = noName
  nameOf (□ A)   = noName
  nameOf (A U B) = noName

  isChiRef : NameRef -> Bool
  isChiRef noName       = false
  isChiRef (chiName i)  = true
  isChiRef (betaName j) = false

  isChi : Formula -> Bool
  isChi A = isChiRef (nameOf A)

  -- A disjunction of named χ's, all the way down its right spine.
  chiChain : Formula -> Bool
  chiChain (var n) = false
  chiChain ⊤       = false
  chiChain ⊥       = false
  chiChain (¬ A)   = false
  chiChain (A ⇒ B) = false
  chiChain (A ∧ B) = isChi (A ∧ B)
  chiChain (A ∨ B) = isChi A ∧ᵇ chiChain B
  chiChain (○ A)   = false
  chiChain (□ A)   = false
  chiChain (A U B) = false

  addNew : Formula -> List Formula -> List Formula
  addNew A acc = if any (A ≡ᶠ_) acc then acc else acc ++ A ∷ []

  -- The named χ's A mentions, left to right, added to acc unless there.
  mutual
    chisIn : Formula -> List Formula -> List Formula
    chisIn A acc = if isChi A then addNew A acc else chisBelow A acc

    chisBelow : Formula -> List Formula -> List Formula
    chisBelow (var n) acc = acc
    chisBelow ⊤       acc = acc
    chisBelow ⊥       acc = acc
    chisBelow (¬ A)   acc = chisIn A acc
    chisBelow (A ⇒ B) acc = chisIn B (chisIn A acc)
    chisBelow (A ∧ B) acc = chisIn B (chisIn A acc)
    chisBelow (A ∨ B) acc = chisIn B (chisIn A acc)
    chisBelow (○ A)   acc = chisIn A acc
    chisBelow (□ A)   acc = chisIn A acc
    chisBelow (A U B) acc = chisIn B (chisIn A acc)

  -- The disjunctions of χ's A mentions, each taken whole.
  mutual
    betasIn : Formula -> List Formula -> List Formula
    betasIn (var n) acc = acc
    betasIn ⊤       acc = acc
    betasIn ⊥       acc = acc
    betasIn (¬ A)   acc = betasIn A acc
    betasIn (A ⇒ B) acc = betasIn B (betasIn A acc)
    betasIn (A ∧ B) acc = betasIn B (betasIn A acc)
    betasIn (A ∨ B) acc =
      if chiChain (A ∨ B) then addNew (A ∨ B) acc else betasIn B (betasIn A acc)
    betasIn (○ A)   acc = betasIn A acc
    betasIn (□ A)   acc = betasIn A acc
    betasIn (A U B) acc = betasIn B (betasIn A acc)

  mutual
    fm : Nat -> Formula -> String
    fm c A = fmAt c A (nameOf A)

    -- A named formula is printed as its name; anything else by its shape.
    fmAt : Nat -> Formula -> NameRef -> String
    fmAt c A noName       = fmShape c A
    fmAt c A (chiName i)  = "χ" <> subscript i
    fmAt c A (betaName j) = "β" <> subscript j

    fmShape : Nat -> Formula -> String
    fmShape c (var n) = showVar n
    fmShape c ⊤       = "⊤"
    fmShape c ⊥       = "⊥"
    fmShape c (¬ A)   = fmNot c A
    fmShape c (A ⇒ B) = impS c (fm 21 A) (fm 20 B)
    fmShape c (A ∧ B) = fmAnd c A B
    fmShape c (A ∨ B) = orS c (fm 22 A) (fm 21 B)
    fmShape c (○ A)   = paren c 30 ("○ " <> fm 30 A)
    fmShape c (□ A)   = paren c 30 ("□ " <> fm 30 A)
    fmShape c (A U B) = untilS c (fm 26 A) (fm 25 B)

    -- the formula  ¬ A ;  ◇ B when A is  □ ¬ B
    fmNot : Nat -> Formula -> String
    fmNot c (□ A)     = fmNotBox c A
    fmNot c A@(var n) = notS c (fm 30 A)
    fmNot c A@⊤       = notS c (fm 30 A)
    fmNot c A@⊥       = notS c (fm 30 A)
    fmNot c A@(¬ _)   = notS c (fm 30 A)
    fmNot c A@(_ ⇒ _) = notS c (fm 30 A)
    fmNot c A@(_ ∧ _) = notS c (fm 30 A)
    fmNot c A@(_ ∨ _) = notS c (fm 30 A)
    fmNot c A@(○ _)   = notS c (fm 30 A)
    fmNot c A@(_ U _) = notS c (fm 30 A)

    -- the formula  ¬ □ A
    fmNotBox : Nat -> Formula -> String
    fmNotBox c (¬ A)     = paren c 30 ("◇ " <> fm 30 A)
    fmNotBox c A@(var n) = notS c ("□ " <> fm 30 A)
    fmNotBox c A@⊤       = notS c ("□ " <> fm 30 A)
    fmNotBox c A@⊥       = notS c ("□ " <> fm 30 A)
    fmNotBox c A@(_ ⇒ _) = notS c ("□ " <> fm 30 A)
    fmNotBox c A@(_ ∧ _) = notS c ("□ " <> fm 30 A)
    fmNotBox c A@(_ ∨ _) = notS c ("□ " <> fm 30 A)
    fmNotBox c A@(○ _)   = notS c ("□ " <> fm 30 A)
    fmNotBox c A@(□ _)   = notS c ("□ " <> fm 30 A)
    fmNotBox c A@(_ U _) = notS c ("□ " <> fm 30 A)

    -- the formula  A ∧ B ;  X ⇔ Y when it is  (X ⇒ Y) ∧ (Y ⇒ X)
    fmAnd : Nat -> Formula -> Formula -> String
    fmAnd c (X ⇒ Y) (Y' ⇒ X') =
      if (X ≡ᶠ X') ∧ᵇ (Y ≡ᶠ Y')
         then paren c 19 (fm 20 X <> " ⇔ " <> fm 20 Y)
         else andS c (fm 23 (X ⇒ Y)) (fm 22 (Y' ⇒ X'))
    fmAnd c A@(_ ⇒ _) B@(var n) = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ ⇒ _) B@⊤       = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ ⇒ _) B@⊥       = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ ⇒ _) B@(¬ _)   = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ ⇒ _) B@(_ ∧ _) = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ ⇒ _) B@(_ ∨ _) = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ ⇒ _) B@(○ _)   = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ ⇒ _) B@(□ _)   = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ ⇒ _) B@(_ U _) = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(var n) B         = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@⊤       B         = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@⊥       B         = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(¬ _)   B         = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ ∧ _) B         = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ ∨ _) B         = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(○ _)   B         = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(□ _)   B         = andS c (fm 23 A) (fm 22 B)
    fmAnd c A@(_ U _) B         = andS c (fm 23 A) (fm 22 B)

showFormula : Formula -> String
showFormula = Named.fm [] [] 0

-- The formula with the conjunctions ns and the disjunctions bs printed by
-- name.
showFormulaNamed : List Formula -> List Formula -> Formula -> String
showFormulaNamed ns bs = Named.fm ns bs 0

-- the abbreviations unfolded
fmRaw : Nat -> Formula -> String
fmRaw c (var n) = showVar n
fmRaw c ⊤       = "⊤"
fmRaw c ⊥       = "⊥"
fmRaw c (¬ A)   = notS c (fmRaw 30 A)
fmRaw c (A ⇒ B) = impS c (fmRaw 21 A) (fmRaw 20 B)
fmRaw c (A ∧ B) = andS c (fmRaw 23 A) (fmRaw 22 B)
fmRaw c (A ∨ B) = orS c (fmRaw 22 A) (fmRaw 21 B)
fmRaw c (○ A)   = paren c 30 ("○ " <> fmRaw 30 A)
fmRaw c (□ A)   = paren c 30 ("□ " <> fmRaw 30 A)
fmRaw c (A U B) = untilS c (fmRaw 26 A) (fmRaw 25 B)

showFormulaRaw : Formula -> String
showFormulaRaw = fmRaw 0

------------------------------------------------------------------------
-- Derivations as numbered Hilbert proofs
--
-- linearise walks the tree premises-first and appends one line per formula
-- proved.  A formula that is already a line is cited by its number and its
-- subtree is not visited again.  For mp d e the line reads  MP i, j  with i the
-- line of the implication (d) and j that of its antecedent (e).  A pc node
-- with the modus ponens steps that discharge its premises is one line,
-- PC i, j, ... : the formula is a tautological consequence of those lines, and
-- the tautology and the partial applications are not printed.

data Justification : Set where
  byAx    : String -> Justification
  byMP    : Nat -> Nat -> Justification
  byGen   : Nat -> Justification
  byPC    : List Nat -> Justification
  byLemma : {A : Formula} -> ⊢ A -> Justification  -- derived in the appendix

-- What a line is, printed on its right: words and formulas in turn, as
-- "¬ □ p carries over while p holds" or "from χ₁"; empty for no note.
data Piece : Set where
  txt : String -> Piece
  fml : Formula -> Piece

Note : Set
Note = List Piece

noNote : Note
noNote = []

record ProofLine : Set where
  constructor proofLine
  field
    formula : Formula
    justif  : Justification
    part    : Nat               -- the part of the proof it was laid out in
    note    : Note

record ProofState : Set where
  constructor proofState
  field
    count   : Nat              -- the number of lines so far
    lines   : List ProofLine   -- the lines, newest first
    current : Nat              -- the part being laid out

data Found : Set where
  notFound : Found
  foundAt  : Nat -> Found

-- the line proving A, searching lines n, n-1, ..., 1
findLine : Formula -> Nat -> List ProofLine -> Found
findLine A zero    ls                       = notFound
findLine A (suc n) []                       = notFound
findLine A (suc n) (proofLine B j p t ∷ ls) =
  if A ≡ᶠ B then foundAt (suc n) else findLine A n ls

pushFound : Formula -> Justification -> Nat -> List ProofLine -> Nat -> Found
         -> ProofState × Nat
pushFound A j n ls p (foundAt i) = proofState n ls p , i
pushFound A j n ls p notFound    = proofState (suc n) (proofLine A j p noNote ∷ ls) p , suc n

-- Add A as a new line, unless an earlier line already proves it; either way
-- return the number of the line that proves A.

push : Formula -> Justification -> ProofState -> ProofState × Nat
push A j (proofState n ls p) = pushFound A j n ls p (findLine A n ls)

axName : {A : Formula} -> ⊢ A -> String
axName k□       = "K□"
axName k○       = "K○"
axName exp      = "Exp"
axName ind      = "Ind"
axName lin      = "Lin"
axName uexp     = "UExp"
axName uev      = "UEv"
axName (pc e)   = "PC"
axName (mp d e) = "MP"
axName (gen d)  = "Gen"

-- Whether the head of a chain of modus ponens is a pc node.
headIsPC : {A : Formula} -> ⊢ A -> Bool
headIsPC (mp d e) = headIsPC d
headIsPC (pc t)   = true
headIsPC k□       = false
headIsPC k○       = false
headIsPC exp      = false
headIsPC ind      = false
headIsPC lin      = false
headIsPC uexp     = false
headIsPC uev      = false
headIsPC (gen d)  = false

-- The last step of MP: the implication is line i and the antecedent has just
-- been laid out as line j, so B follows by MP i, j.  linGen is the same for
-- Gen, after its premise.

linMP2 : Formula -> Nat -> ProofState × Nat -> ProofState × Nat
linMP2 B i (s , j) = push B (byMP i j) s

linGen : Formula -> ProofState × Nat -> ProofState × Nat
linGen A (s , i) = push A (byGen i) s

-- The premises of a pc chain so far, and one more.
oneLine : ProofState × Nat -> ProofState × List Nat
oneLine (s , i) = s , i ∷ []

moreLine : List Nat -> ProofState × Nat -> ProofState × List Nat
moreLine is (s , j) = s , is ++ j ∷ []

-- The last premise laid out: the conclusion by PC from all of them.
linPCEnd : Formula -> List Nat -> ProofState × Nat -> ProofState × Nat
linPCEnd B is (s , j) = push B (byPC (is ++ j ∷ [])) s

mutual
  linearise : {A : Formula} -> ⊢ A -> ProofState -> ProofState × Nat
  linearise {A} d (proofState n ls p) = linFound d (proofState n ls p) (findLine A n ls)

  linFound : {A : Formula} -> ⊢ A -> ProofState -> Found -> ProofState × Nat
  linFound d s (foundAt i) = s , i
  linFound d s notFound    = linNew d s

  linNew : {A : Formula} -> ⊢ A -> ProofState -> ProofState × Nat
  linNew {A} (mp d e) s = linMPOr (headIsPC d) A d e s
  linNew {A} (gen d)  s = linGen A (linearise d s)
  linNew {A} d@k□     s = push A (byAx (axName d)) s
  linNew {A} d@k○     s = push A (byAx (axName d)) s
  linNew {A} d@exp    s = push A (byAx (axName d)) s
  linNew {A} d@ind    s = push A (byAx (axName d)) s
  linNew {A} d@lin    s = push A (byAx (axName d)) s
  linNew {A} d@uexp   s = push A (byAx (axName d)) s
  linNew {A} d@uev    s = push A (byAx (axName d)) s
  linNew {A} (pc e)   s = push A (byPC []) s

  -- mp d e: one PC line when d is a pc chain, else  MP i, j .
  linMPOr : Bool -> (B : Formula) {A : Formula} -> ⊢ A ⇒ B -> ⊢ A -> ProofState
         -> ProofState × Nat
  linMPOr true  B d e s = linPCLast B (linPCArgs d s) e
  linMPOr false B d e s = linMP B (linearise d s) e

  -- The lines of the premises a pc chain has discharged so far.
  linPCArgs : {A : Formula} -> ⊢ A -> ProofState -> ProofState × List Nat
  linPCArgs (mp d e) s = linPCMore (linPCArgs d s) e
  linPCArgs (pc t)   s = s , []
  linPCArgs d@k□     s = oneLine (linearise d s)
  linPCArgs d@k○     s = oneLine (linearise d s)
  linPCArgs d@exp    s = oneLine (linearise d s)
  linPCArgs d@ind    s = oneLine (linearise d s)
  linPCArgs d@lin    s = oneLine (linearise d s)
  linPCArgs d@uexp   s = oneLine (linearise d s)
  linPCArgs d@uev    s = oneLine (linearise d s)
  linPCArgs d@(gen _) s = oneLine (linearise d s)

  linPCMore : {A : Formula} -> ProofState × List Nat -> ⊢ A -> ProofState × List Nat
  linPCMore (s , is) e = moreLine is (linearise e s)

  linPCLast : (B : Formula) {A : Formula} -> ProofState × List Nat -> ⊢ A
           -> ProofState × Nat
  linPCLast B (s , is) e = linPCEnd B is (linearise e s)

  linMP : (B : Formula) {A : Formula} -> ProofState × Nat -> ⊢ A
       -> ProofState × Nat
  linMP B (s , i) e = linMP2 B i (linearise e s)

justifText : (Nat -> String) -> String -> Justification -> String
justifText c l (byAx s)       = s
justifText c l (byMP i j)     = "MP " <> c i <> ", " <> c j
justifText c l (byGen i)      = "Gen " <> c i
justifText c l (byPC [])      = "PC"
justifText c l (byPC (i ∷ is)) = "PC " <> commaSep (map c (i ∷ is))
justifText c l (byLemma d)    = "see " <> l

-- one printed line of a proof
record Printed : Set where
  constructor printed
  field
    number  : String
    justif  : String
    formula : String
    note    : String
    part    : Nat

-- Only the lines the conclusion rests on are printed: walking from the
-- newest line down, a line is kept when a kept line cites it, starting from
-- the line that proves the conclusion.  A pc chain can lay out a premise
-- and then find its conclusion proved already; such a premise, and anything
-- proved after the conclusion, goes.  The kept lines are numbered afresh.

cites : Justification -> List Nat
cites (byAx _)    = []
cites (byMP i j)  = i ∷ j ∷ []
cites (byGen i)   = i ∷ []
cites (byPC is)   = is
cites (byLemma _) = []

-- The kept lines with their old numbers, oldest first: n is the number of
-- the newest line still to look at.
keptLines : Nat -> List ProofLine -> List Nat -> List (Nat × ProofLine)
         -> List (Nat × ProofLine)
keptLines zero    ls       need acc = acc
keptLines (suc n) []       need acc = acc
keptLines (suc n) (l ∷ ls) need acc =
  if any (suc n ≡ⁿ_) need
     then keptLines n ls (cites (ProofLine.justif l) ++ need) ((suc n , l) ∷ acc)
     else keptLines n ls need acc

-- The new number of the line numbered old, counting the lines from k.
newNumber : Nat -> Nat -> List (Nat × ProofLine) -> Nat
newNumber old k []              = zero
newNumber old k ((o , _) ∷ ols) = if old ≡ⁿ o then k else newNumber old (suc k) ols

-- An axiom instance that one MP or PC line cites, and nothing else, is not
-- printed on a line of its own: the citing line names the axiom instead,
-- as in  PC 7, 15, K○, Exp .

timesCited : Nat -> List (Nat × ProofLine) -> Nat
timesCited i []              = zero
timesCited i ((_ , l) ∷ ols) =
  length (filter (i ≡ⁿ_) (cites (ProofLine.justif l))) + timesCited i ols

isGenOf : Nat -> Justification -> Bool
isGenOf i (byAx _)    = false
isGenOf i (byMP _ _)  = false
isGenOf i (byGen k)   = i ≡ⁿ k
isGenOf i (byPC _)    = false
isGenOf i (byLemma _) = false

genCites : Nat -> List (Nat × ProofLine) -> Bool
genCites i []              = false
genCites i ((_ , l) ∷ ols) = isGenOf i (ProofLine.justif l) ∨ᵇ genCites i ols

foldOne : List (Nat × ProofLine) -> Nat -> Justification -> List (Nat × String)
foldOne kept o (byAx a) =
  if (timesCited o kept ≡ⁿ 1) ∧ᵇ ¬ᵇ genCites o kept then (o , a) ∷ [] else []
foldOne kept o (byMP _ _)  = []
foldOne kept o (byGen _)   = []
foldOne kept o (byPC _)    = []
foldOne kept o (byLemma _) = []

-- The folded axiom lines: old number and axiom name.
foldedAxioms : List (Nat × ProofLine) -> List (Nat × String)
foldedAxioms kept = concatMap (λ q -> foldOne kept (fst q) (ProofLine.justif (snd q))) kept

isFolded : List (Nat × String) -> Nat -> Bool
isFolded fs o = any (λ q -> o ≡ⁿ fst q) fs

foldedName : Nat -> List (Nat × String) -> String -> String
foldedName old []             other = other
foldedName old ((o , a) ∷ fs) other = if old ≡ⁿ o then a else foldedName old fs other

-- How a line is cited: by its new number among the shown lines, or, folded,
-- by its axiom.
citeOf : List (Nat × String) -> List (Nat × ProofLine) -> Nat -> String
citeOf fs shown o = foldedName o fs (showNat (newNumber o 1 shown))

isLemma : Justification -> Bool
isLemma (byAx _)    = false
isLemma (byMP _ _)  = false
isLemma (byGen _)   = false
isLemma (byPC _)    = false
isLemma (byLemma _) = true

-- The names a proof uses: the members of cands its lines mention (χ), and
-- the disjunctions of those (β), each in order of first mention.
usedChis : List Formula -> List (Nat × ProofLine) -> List Formula -> List Formula
usedChis cands []                          acc = acc
usedChis cands ((_ , proofLine A _ _ _) ∷ ols) acc =
  usedChis cands ols (Named.chisIn cands [] A acc)

usedBetas : List Formula -> List (Nat × ProofLine) -> List Formula -> List Formula
usedBetas cands []                          acc = acc
usedBetas cands ((_ , proofLine A _ _ _) ∷ ols) acc =
  usedBetas cands ols (Named.betasIn cands [] A acc)

addAll : List Formula -> List Formula -> List Formula
addAll []       acc = acc
addAll (X ∷ Xs) acc = addAll Xs (Named.addNew [] [] X acc)

pieceText : List Formula -> List Formula -> Piece -> String
pieceText ns bs (txt s) = s
pieceText ns bs (fml A) = showFormulaNamed ns bs A

noteText : List Formula -> List Formula -> Note -> String
noteText ns bs []       = ""
noteText ns bs (x ∷ xs) = pieceText ns bs x <> noteText ns bs xs

-- The shown lines as printed: number, justification (a lemma line names its
-- appendix entry, A1, A2, ...), formula and note.
printedOf : List Formula -> List Formula -> (Nat -> String) -> List (Nat × ProofLine)
         -> Nat -> List (Nat × ProofLine) -> List Printed
printedOf ns bs c lemmas k []                              = []
printedOf ns bs c lemmas k ((o , proofLine A j p t) ∷ ols) =
  printed (showNat k) (justifText c ("A" <> showNat (newNumber o 1 lemmas)) j)
          (showFormulaNamed ns bs A) (noteText ns bs t) p
  ∷ printedOf ns bs c lemmas (suc k) ols

justWidth : List Printed -> Nat
justWidth []                         = zero
justWidth (printed _ j _ _ _ ∷ rs) = strLen j ⊔ justWidth rs

lineText : Nat -> Nat -> Printed -> String
lineText nw jw (printed k j f n p) =
  padL nw k <> "  " <> padR jw j <> "  " <> f
  <> (if strLen n ≡ⁿ 0 then "" else ("    -- " <> n))

headLines : String -> List String
headLines h = if strLen h ≡ⁿ 0 then [] else ("" ∷ h ∷ [])

-- The lines, with the heading of each part where the part changes.
linesWithHeads : (Nat -> String) -> Nat -> Nat -> Nat -> List Printed -> List String
linesWithHeads hd prev nw jw []       = []
linesWithHeads hd prev nw jw (r ∷ rs) =
  (if Printed.part r ≡ⁿ prev then [] else headLines (hd (Printed.part r)))
  ++ lineText nw jw r ∷ linesWithHeads hd (Printed.part r) nw jw rs

nameLines : Nat -> List Formula -> List String
nameLines i []       = []
nameLines i (X ∷ Xs) = ("  χ" <> subscript i <> " := " <> showFormula X) ∷ nameLines (suc i) Xs

betaLines : List Formula -> Nat -> List Formula -> List String
betaLines chis j []       = []
betaLines chis j (B ∷ Bs) =
  ("  β" <> subscript j <> " := " <> showFormulaNamed chis [] B) ∷ betaLines chis (suc j) Bs

namesBlock : List Formula -> List Formula -> List String
namesBlock []       bs       = []
namesBlock (X ∷ Xs) []       =
  "where each χᵢ is the characteristic formula of a state:"
  ∷ nameLines 1 (X ∷ Xs) ++ "" ∷ []
namesBlock (X ∷ Xs) (B ∷ Bs) =
  "where each χᵢ is the characteristic formula of a state, and each βⱼ a set of them:"
  ∷ nameLines 1 (X ∷ Xs) ++ betaLines (X ∷ Xs) 1 (B ∷ Bs) ++ "" ∷ []

-- The lines of a laid-out proof that the line root rests on, folded,
-- renumbered and printed with the names ns and bs, under the headings hd.
record Body : Set where
  constructor body
  field
    shown  : List (Nat × ProofLine)
    folded : List (Nat × String)

-- Values used more than once are passed as arguments, which Agda's
-- evaluator shares, rather than bound in a where block, which it recomputes
-- at every use.
bodyWith : List (Nat × ProofLine) -> List (Nat × String) -> Body
bodyWith kept fs = body (filter (λ q -> ¬ᵇ isFolded fs (fst q)) kept) fs

bodyFrom : List (Nat × ProofLine) -> Body
bodyFrom kept = bodyWith kept (foldedAxioms kept)

bodyOf : ProofState × Nat -> Body
bodyOf (proofState n ls p , root) = bodyFrom (keptLines n ls (root ∷ []) [])

-- The justification column is as wide as its widest entry, at most 14.
capped : Nat -> Nat
capped w = if w ≤ⁿ 14 then w else 14

tableLines : (Nat -> String) -> Nat -> List Printed -> List String
tableLines hd nw table = linesWithHeads hd 0 nw (capped (justWidth table)) table

bodyLines : List Formula -> List Formula -> (Nat -> String) -> Body -> List String
bodyLines ns bs hd (body shown fs) =
  tableLines hd (strLen (showNat (length shown)))
    (printedOf ns bs (citeOf fs shown)
       (filter (λ q -> isLemma (ProofLine.justif (snd q))) shown) 1 shown)

-- The appendix: each lemma line's derivation, laid out on its own.
appendixLines : List Formula -> List Formula -> Nat -> List (Nat × ProofLine) -> List String
appendixLines ns bs k []                                  = []
appendixLines ns bs k ((o , proofLine A (byLemma d) p t) ∷ ols) =
  ("" ∷ ("A" <> showNat k <> ". " <> noteText ns bs t) ∷ [])
  ++ bodyLines ns bs (λ _ -> "") (bodyOf (linearise d (proofState zero [] zero)))
  ++ appendixLines ns bs (suc k) ols
appendixLines ns bs k ((o , proofLine A (byAx _) p t) ∷ ols)   = appendixLines ns bs k ols
appendixLines ns bs k ((o , proofLine A (byMP _ _) p t) ∷ ols) = appendixLines ns bs k ols
appendixLines ns bs k ((o , proofLine A (byGen _) p t) ∷ ols)  = appendixLines ns bs k ols
appendixLines ns bs k ((o , proofLine A (byPC _) p t) ∷ ols)   = appendixLines ns bs k ols

-- Why the appendix is there, printed at its head.
appendixIntro : List String
appendixIntro =
  "Some transition facts say something simple but take many lines to derive,"
  ∷ "and their derivations have nothing to do with the states or the"
  ∷ "certificate.  So that they do not interrupt the argument, the proof above"
  ∷ "states each on one line, citing it as \"see A1\", \"see A2\", ..., and each"
  ∷ "is derived here in full, numbered on its own."
  ∷ []

-- A whole printed proof of A: the names, a plan, the body under its
-- headings, and the appendix.  cands are the formulas that may be named χ,
-- named in order of first mention in the body, then those of extra, which
-- the plan mentions; plan and hd are given the names.
proofText : List Formula -> List Formula
         -> (List Formula -> List Formula -> List String)
         -> (List Formula -> List Formula -> Nat -> String)
         -> Formula -> ProofState × Nat -> List String
proofText cands extra plan hd A laid = withBody (bodyOf laid)
  where
    withNames : Body -> List Formula -> List Formula -> List String
    withNames b chis bs =
      ("⊢ " <> showFormula A) ∷ "" ∷ namesBlock chis bs ++ plan chis bs
      ++ bodyLines chis bs (hd chis bs) b
      ++ appendix (filter (λ q -> isLemma (ProofLine.justif (snd q))) (Body.shown b))
      where
        appendix : List (Nat × ProofLine) -> List String
        appendix []       = []
        appendix (l ∷ ls) =
          "" ∷ "Appendix: lemmas" ∷ appendixIntro ++ appendixLines chis bs 1 (l ∷ ls)

    withBody : Body -> List String
    withBody b = withNames b (addAll extra (usedChis cands (Body.shown b) []))
                             (usedBetas cands (Body.shown b) [])

-- The flat print: the derivation in its own order, one part, no headings.
flatLines : List Formula -> {A : Formula} -> ⊢ A -> List String
flatLines cands {A} d =
  proofText cands [] (λ _ _ -> []) (λ _ _ _ -> "") A (linearise d (proofState zero [] zero))

proofLines : {A : Formula} -> ⊢ A -> List String
proofLines d = flatLines [] d

renderDeriv : {A : Formula} -> ⊢ A -> String
renderDeriv d = unlines (proofLines d)

------------------------------------------------------------------------
-- The organised print: the parts of an outline (LTL.8-Procedures.Outline)
-- in order, each under its heading.  A transition fact with a derivation of
-- more than a dozen nodes is a lemma: one line here, derived in the appendix.

setPart : Nat -> ProofState -> ProofState
setPart k (proofState n ls p) = proofState n ls k

keepNote : Note -> Note -> Note
keepNote []       t = t
keepNote (x ∷ xs) t = x ∷ xs

-- Give line i the note t, unless it has one.
noteLine : Nat -> Note -> Nat -> List ProofLine -> List ProofLine
noteLine i t zero    ls                         = ls
noteLine i t (suc n) []                         = []
noteLine i t (suc n) (proofLine A j p o ∷ ls) =
  if i ≡ⁿ suc n then (proofLine A j p (keepNote o t) ∷ ls)
                 else (proofLine A j p o ∷ noteLine i t n ls)

withNote : Note -> ProofState × Nat -> ProofState
withNote t (proofState n ls p , i) = proofState n (noteLine i t n ls) p

layOut : Bool -> Note -> {A : Formula} -> ⊢ A -> ProofState -> ProofState
layOut true  t {A} d s = withNote t (push A (byLemma d) s)
layOut false t     d s = withNote t (linearise d s)

-- What a transition fact at an atom says, in words.
factWords : FactKind -> Note
factWords (aboutNext B)     = txt "what " ∷ fml (○ B) ∷ txt " says of the next state" ∷ []
factWords (boxHeld A)       = fml (□ A) ∷ txt " carries over to the next state" ∷ []
factWords (boxFailed A)     =
  fml (¬ □ A) ∷ txt " carries over while " ∷ fml A ∷ txt " holds" ∷ []
factWords (untilHeld A B)   =
  fml (A U B) ∷ txt " carries over while " ∷ fml B ∷ txt " fails" ∷ []
factWords (untilFailed A B) =
  fml (¬ (A U B)) ∷ txt " carries over while " ∷ fml A ∷ txt " holds" ∷ []

module _ (P : Formula) where

  layItem : Item P -> ProofState -> ProofState
  layItem (item plain       F d) s = layOut false noNote d s
  layItem (item (fact k)    F d) s = layOut (12 <ⁿ derivSize d) (factWords k) d s
  layItem (item (stepOf v)  F d) s = layOut false (txt "from " ∷ fml (chi P v) ∷ []) d s

  layItems : List (Item P) -> ProofState -> ProofState
  layItems []       s = s
  layItems (i ∷ is) s = layItems is (layItem i s)

  laySections : Nat -> List (Section P) -> ProofState -> ProofState
  laySections k []                   s = s
  laySections k (section h is ∷ ss) s = laySections (suc k) ss (layItems is (setPart k s))

  statesText : List Formula -> List Formula -> List (Val P) -> String
  statesText ns bs vs = commaSep (map (λ v -> showFormulaNamed ns bs (chi P v)) vs)

  whyText : List Formula -> List Formula -> Why P -> String
  whyText ns bs isSink                 = "a sink: no successor is left"
  whyText ns bs (promises (ev□ A))     =
    showFormulaNamed ns bs (¬ □ A) <> " is promised, but " <> showFormulaNamed ns bs A
    <> " never fails"
  whyText ns bs (promises (evU A B))   =
    showFormulaNamed ns bs (A U B) <> " is promised, but " <> showFormulaNamed ns bs B
    <> " never holds"

  headingText : List Formula -> List Formula -> Heading P -> String
  headingText ns bs stateConditionH   = "The state condition"
  headingText ns bs factsH            = "Transition facts: what each state demands of the next"
  headingText ns bs stepsH            = "Step lemmas: each state steps into its successors"
  headingText ns bs (removalH k vs w) =
    "Removal " <> showNat k <> ": " <> statesText ns bs vs <> ", " <> whyText ns bs w
  headingText ns bs conclusionH       = "Conclusion"

  -- The plan: the removals in order, before the details.
  planLines : List Formula -> List Formula -> List (Section P) -> List String
  planLines ns bs ss = plan (concatMap removal ss)
    where
      removal : Section P -> List String
      removal (section (removalH k vs w) is) =
        ("  " <> showNat k <> ". " <> statesText ns bs vs <> ", " <> whyText ns bs w) ∷ []
      removal (section stateConditionH is) = []
      removal (section factsH is)          = []
      removal (section stepsH is)          = []
      removal (section conclusionH is)     = []

      plan : List String -> List String
      plan []       = []
      plan (l ∷ ls) = "The certificate removes the states of Ust, in this order:" ∷ l ∷ ls

rootOf : Formula -> ProofState -> Nat
rootOf A (proofState n ls p) = rootFound (findLine A n ls)
  where
    rootFound : Found -> Nat
    rootFound notFound    = zero
    rootFound (foundAt i) = i

-- The organised proof of Q from a certificate for Ust (¬ Q).
organisedLines : (Q : Formula) -> Cert (¬ Q) (evPreds (¬ Q)) (Ust (¬ Q)) -> List String
organisedLines Q c = withSections (outline Q c)
  where
    withLaid : List (Section (¬ Q)) -> ProofState -> List String
    -- The χ's are computed once (from Ust), and passed on by name.
    withLaid secs laid = withChis (map (chi (¬ Q)) (Ust (¬ Q)))
      where
        withChis : List Formula -> List String
        withChis chis =
          proofText chis chis (λ ns bs -> planLines (¬ Q) ns bs secs)
                    (λ ns bs k -> headingText (¬ Q) ns bs
                                    (nth (map Section.heading secs) (k ∸ 1) conclusionH))
                    Q (laid , rootOf Q laid)

    withSections : List (Section (¬ Q)) -> List String
    withSections secs = withLaid secs (laySections (¬ Q) 1 secs (proofState zero [] zero))

------------------------------------------------------------------------
-- Derivations as trees
--
-- Each node is  rule  formula ; the children of  MP  are the implication and
-- then its antecedent.  Below depth n a subtree is shown as ⋮ .  pre is the
-- prefix of the node's own line, rest the prefix its children continue from.

mutual
  treeS : {A : Formula} -> Nat -> String -> String -> ⊢ A -> List String
  treeS     zero    pre rest d = (pre <> "⋮") ∷ []
  treeS {A} (suc n) pre rest d =
    (pre <> padR 3 (axName d) <> "  " <> showFormula A) ∷ treeKids n rest d

  treeKids : {A : Formula} -> Nat -> String -> ⊢ A -> List String
  treeKids n rest (mp d e) = treeS n (rest <> "├─ ") (rest <> "│  ") d ++
                             treeS n (rest <> "└─ ") (rest <> "   ") e
  treeKids n rest (gen d)  = treeS n (rest <> "└─ ") (rest <> "   ") d
  treeKids n rest k□       = []
  treeKids n rest k○       = []
  treeKids n rest exp      = []
  treeKids n rest ind      = []
  treeKids n rest lin      = []
  treeKids n rest uexp     = []
  treeKids n rest uev      = []
  treeKids n rest (pc e)   = []

treeLines : {A : Formula} -> Nat -> ⊢ A -> List String
treeLines n d = treeS n "" "" d

renderTree : {A : Formula} -> Nat -> ⊢ A -> String
renderTree n d = unlines (treeLines n d)

------------------------------------------------------------------------
-- Countermodels
--
-- A countermodel starting at v0, with stem s and cycle c, runs
--   v0, s               (a walk from v0 into the cycle)
--   c, c, c, ...        (the cycle, repeated forever)
-- and Q is false at time 0.  Each time point is shown as the set of variables
-- true there.

isVar : Formula -> Bool
isVar (var n) = true
isVar ⊤       = false
isVar ⊥       = false
isVar (¬ A)   = false
isVar (A ⇒ B) = false
isVar (A ∧ B) = false
isVar (A ∨ B) = false
isVar (○ A)   = false
isVar (□ A)   = false
isVar (A U B) = false

stateStr : (P : Formula) -> Val P -> String
stateStr P v =
  "{" <> commaSep (map showFormula (filter (λ A -> holdsIn P v A)
                                           (filter isVar (atoms P)))) <> "}"

statesLines : (P : Formula) -> Nat -> List (Val P) -> List String
statesLines P i []       = []
statesLines P i (v ∷ vs) =
  ("  " <> padL 3 (showNat i) <> "  " <> stateStr P v) ∷ statesLines P (suc i) vs

cmLines : (Q : Formula) -> Countermodel Q -> List String
cmLines Q c =
  ("⊬ " <> showFormula Q) ∷ ""
  ∷ "Countermodel: the formula is false at time 0.  Variables true at each time:"
  ∷ statesLines (¬ Q) zero (Countermodel.start c ∷ cmStem Q c)
  ++ "then repeating forever:"
  ∷ statesLines (¬ Q) loopStart (cmCycle Q c)
  ++ ("  (back to time " <> showNat loopStart <> ")") ∷ []
  where
    loopStart : Nat
    loopStart = suc (length (cmStem Q c))

renderCM : (Q : Formula) -> Countermodel Q -> String
renderCM Q c = unlines (cmLines Q c)

------------------------------------------------------------------------
-- Entry points

-- The organised print, from the certificate decide used.
resultLines : (Q : Formula) -> ⊢ Q ⊎ Countermodel Q -> List String
resultLines Q (inl d) = viaCert (sccGraph (¬ Q))
  where
    viaCert : FairIn (¬ Q) (evPreds (¬ Q)) (Ust (¬ Q)) ⊎ Cert (¬ Q) (evPreds (¬ Q)) (Ust (¬ Q))
           -> List String
    viaCert (inr c) = organisedLines Q c
    viaCert (inl f) = flatLines (map (chi (¬ Q)) (Ust (¬ Q))) d
resultLines Q (inr c) = cmLines Q c

-- The flat print: the derivation in its own order, still with names.
flatResultLines : (Q : Formula) -> ⊢ Q ⊎ Countermodel Q -> List String
flatResultLines Q (inl d) = flatLines (map (chi (¬ Q)) (Ust (¬ Q))) d
flatResultLines Q (inr c) = cmLines Q c

-- one String per line: what plain C-c C-n displays best
proveLines : Formula -> List String
proveLines Q = fromSearch (sccGraph (¬ Q))
  where
    -- A certificate is printed from directly, without running the search
    -- again for decide; a fair loop is decide's countermodel.
    fromSearch : FairIn (¬ Q) (evPreds (¬ Q)) (Ust (¬ Q)) ⊎ Cert (¬ Q) (evPreds (¬ Q)) (Ust (¬ Q))
              -> List String
    fromSearch (inr c) = organisedLines Q c
    fromSearch (inl f) = resultLines Q (decide Q)

prove : Formula -> String
prove Q = unlines (proveLines Q)

proveFlatLines : Formula -> List String
proveFlatLines Q = flatResultLines Q (decide Q)

proveFlat : Formula -> String
proveFlat Q = unlines (proveFlatLines Q)

proveTree : Nat -> Formula -> String
proveTree n Q = go (decide Q)
  where
    go : ⊢ Q ⊎ Countermodel Q -> String
    go (inl d) = renderTree n d
    go (inr c) = renderCM Q c
