{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.9-Display.Pretty -- the procedure's answers as readable text.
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
--   prove Q          renders decide Q.  A proof opens with a sketch (the
--                    states as a table, where each steps, why each removal
--                    goes), then lays out the parts of
--                    LTL.9-Display.Outline under headings.  A use of one
--                    of the proof's recurring derived rules (a longer
--                    transition, a step lemma, a refutation, a join) is
--                    one line citing its premises; each rule is derived
--                    once, in an appendix, at one of its uses, with letters
--                    for what changes from use to use.
--   proveFlat Q      the same derivation as one list, in derivation order.
--   proveLines Q     prove Q as one String per line.
--
-- Both open with the proof's size: its numbered lines, and those of the
-- appendix.  Both name the characteristic formula of each state χᵢ and each set of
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

module LTL.9-Display.Pretty where

open import LTL.8-Procedures.Everything public
open import LTL.9-Display.Inspect public
open import LTL.9-Display.Trace
open import LTL.9-Display.Outline
open import Agda.Builtin.String public using (String)
open import Agda.Builtin.String
  using (primStringAppend; primShowNat; primStringToList; primStringFromList;
         primStringEquality)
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
  noName     : NameRef
  chiName    : Nat -> NameRef
  betaName   : Nat -> NameRef
  letterName : String -> NameRef

-- The printer, with the conjunctions ns printed by name, the i-th as χᵢ, and
-- the disjunctions bs, the j-th as βⱼ.  A characteristic formula with one
-- literal is no conjunction, so it keeps its text.

module Named (ls : Letters) (ns bs : List Formula) where

  refOf : (Nat -> NameRef) -> Nat -> NameRef
  refOf k zero    = noName
  refOf k (suc i) = k (suc i)

  shapeName : Formula -> NameRef
  shapeName (var n) = noName
  shapeName ⊤       = noName
  shapeName ⊥       = noName
  shapeName (¬ A)   = noName
  shapeName (A ⇒ B) = noName
  shapeName (A ∧ B) = refOf chiName (position (A ∧ B) 1 ns)
  shapeName (A ∨ B) = refOf betaName (position (A ∨ B) 1 bs)
  shapeName (○ A)   = noName
  shapeName (□ A)   = noName
  shapeName (A U B) = noName

  -- A letter, as a rule's appendix entry gives one, comes first.
  letterOf : Formula -> Letters -> NameRef
  letterOf A []             = noName
  letterOf A ((B , l) ∷ ls) = if A ≡ᶠ B then letterName l else letterOf A ls

  orElse : NameRef -> NameRef -> NameRef
  orElse noName         r = r
  orElse (chiName i)    r = chiName i
  orElse (betaName j)   r = betaName j
  orElse (letterName l) r = letterName l

  nameOf : Formula -> NameRef
  nameOf A = orElse (letterOf A ls) (shapeName A)

  isChiRef : NameRef -> Bool
  isChiRef noName         = false
  isChiRef (chiName i)    = true
  isChiRef (betaName j)   = false
  isChiRef (letterName l) = false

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

  -- a name as printed
  refText : NameRef -> String
  refText noName         = ""
  refText (chiName i)    = "χ" <> subscript i
  refText (betaName j)   = "β" <> subscript j
  refText (letterName l) = l

  mutual
    fm : Nat -> Formula -> String
    fm c A = fmAt c A (nameOf A)

    -- A named formula is printed as its name; anything else by its shape.
    fmAt : Nat -> Formula -> NameRef -> String
    fmAt c A noName       = fmShape c A
    fmAt c A (chiName i)  = "χ" <> subscript i
    fmAt c A (betaName j) = "β" <> subscript j
    fmAt c A (letterName l) = l

    fmShape : Nat -> Formula -> String
    fmShape c (var n) = showVar n
    fmShape c ⊤       = "⊤"
    fmShape c ⊥       = "⊥"
    fmShape c (¬ A)   = fmNotNamed c A (nameOf A)
    fmShape c (A ⇒ B) = impS c (fm 21 A) (fm 20 B)
    fmShape c (A ∧ B) = fmAnd c A B
    fmShape c (A ∨ B) = orS c (fm 22 A) (fm 21 B)
    fmShape c (○ A)   = paren c 30 ("○ " <> fm 30 A)
    fmShape c (□ A)   = paren c 30 ("□ " <> fm 30 A)
    fmShape c (A U B) = untilS c (fm 26 A) (fm 25 B)

    -- ¬ A with A named keeps the name, so no abbreviation hides it
    fmNotNamed : Nat -> Formula -> NameRef -> String
    fmNotNamed c A noName         = fmNot c A
    fmNotNamed c A (chiName i)    = notS c (fm 30 A)
    fmNotNamed c A (betaName j)   = notS c (fm 30 A)
    fmNotNamed c A (letterName l) = notS c (fm 30 A)

    -- ¬ □ ¬ A as ◇ A, unless ¬ A is named
    fmDiamond : Nat -> Formula -> NameRef -> String
    fmDiamond c A noName         = paren c 30 ("◇ " <> fm 30 A)
    fmDiamond c A (chiName i)    = notS c ("□ " <> refText (chiName i))
    fmDiamond c A (betaName j)   = notS c ("□ " <> refText (betaName j))
    fmDiamond c A (letterName l) = notS c ("□ " <> l)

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
    fmNotBox c (¬ A)     = fmDiamond c A (nameOf (¬ A))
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
showFormula = Named.fm [] [] [] 0

-- The formula with the conjunctions ns and the disjunctions bs printed by
-- name.
showFormulaNamed : List Formula -> List Formula -> Formula -> String
showFormulaNamed ns bs = Named.fm [] ns bs 0

-- The same, with the letters ls first.
showLettered : Letters -> List Formula -> List Formula -> Formula -> String
showLettered ls ns bs = Named.fm ls ns bs 0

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
  byAx      : String -> Justification
  byMP      : Nat -> Nat -> Justification
  byGen     : Nat -> Justification
  byPC      : List Nat -> Justification
  byPremise : Justification              -- what a rule's appendix entry assumes
  -- A derived rule applied to the lines cited: its name, and for its
  -- appendix entry the derivation of this use, its premises, letters and
  -- statement.
  byRule    : String -> List Nat -> {A : Formula} -> ⊢ A -> List Formula -> Letters
           -> Note -> Justification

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

------------------------------------------------------------------------
-- Citations: line numbers, and axioms folded into the citing line.  A run
-- of consecutive numbers prints as a range, 65–70, and a repeated axiom
-- once with a count, K○ ×3.

data Cite : Set where
  num : Nat -> Cite
  ax  : String -> Cite

rangeText : Nat -> Nat -> String
rangeText a b =
  if a ≡ⁿ b then showNat a
  else (if suc a ≡ⁿ b then (showNat a <> ", " <> showNat b)
        else (showNat a <> "–" <> showNat b))

timesText : String -> Nat -> String
timesText s n = if n ≡ⁿ 1 then s else (s <> " ×" <> showNat n)

mutual
  runs : List Cite -> List String
  runs []           = []
  runs (num k ∷ cs) = numRun k k cs
  runs (ax s ∷ cs)  = axRun s 1 cs

  numRun : Nat -> Nat -> List Cite -> List String
  numRun a b []           = rangeText a b ∷ []
  numRun a b (num k ∷ cs) =
    if k ≡ⁿ suc b then numRun a k cs else (rangeText a b ∷ numRun k k cs)
  numRun a b (ax s ∷ cs)  = rangeText a b ∷ axRun s 1 cs

  axRun : String -> Nat -> List Cite -> List String
  axRun s n []           = timesText s n ∷ []
  axRun s n (num k ∷ cs) = timesText s n ∷ numRun k k cs
  axRun s n (ax t ∷ cs)  =
    if primStringEquality s t then axRun s (suc n) cs else (timesText s n ∷ axRun t 1 cs)

citesText : List Cite -> String
citesText cs = commaSep (runs cs)

-- A derived rule's name, set apart from PC, MP and Gen: [block-D].
ruleLabel : String -> String
ruleLabel r = "[" <> r <> "]"

justifText : (Nat -> Cite) -> Justification -> String
justifText c (byAx s)                    = s
justifText c (byMP i j)                  = "MP " <> commaSep (runs (c i ∷ [])) <> ", "
                                           <> commaSep (runs (c j ∷ []))
justifText c (byGen i)                   = "Gen " <> citesText (c i ∷ [])
justifText c (byPC [])                   = "PC"
justifText c (byPC (i ∷ is))             = "PC " <> citesText (map c (i ∷ is))
justifText c byPremise                   = "premise"
justifText c (byRule r [] d ps ls t)       = ruleLabel r
justifText c (byRule r (i ∷ is) d ps ls t) = ruleLabel r <> " " <> citesText (map c (i ∷ is))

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
cites (byAx _)               = []
cites (byMP i j)             = i ∷ j ∷ []
cites (byGen i)              = i ∷ []
cites (byPC is)              = is
cites byPremise              = []
cites (byRule _ is _ _ _ _)  = is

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
isGenOf i (byAx _)              = false
isGenOf i (byMP _ _)            = false
isGenOf i (byGen k)             = i ≡ⁿ k
isGenOf i (byPC _)              = false
isGenOf i byPremise             = false
isGenOf i (byRule _ _ _ _ _ _)  = false

genCites : Nat -> List (Nat × ProofLine) -> Bool
genCites i []              = false
genCites i ((_ , l) ∷ ols) = isGenOf i (ProofLine.justif l) ∨ᵇ genCites i ols

foldOne : List (Nat × ProofLine) -> Nat -> Justification -> List (Nat × String)
foldOne kept o (byAx a) =
  if (timesCited o kept ≡ⁿ 1) ∧ᵇ ¬ᵇ genCites o kept then (o , a) ∷ [] else []
foldOne kept o (byMP _ _)           = []
foldOne kept o (byGen _)            = []
foldOne kept o (byPC _)             = []
foldOne kept o byPremise            = []
foldOne kept o (byRule _ _ _ _ _ _) = []

-- The folded axiom lines: old number and axiom name.
foldedAxioms : List (Nat × ProofLine) -> List (Nat × String)
foldedAxioms kept = concatMap (λ q -> foldOne kept (fst q) (ProofLine.justif (snd q))) kept

isFolded : List (Nat × String) -> Nat -> Bool
isFolded fs o = any (λ q -> o ≡ⁿ fst q) fs

foldedCite : Nat -> List (Nat × String) -> Cite -> Cite
foldedCite old []             other = other
foldedCite old ((o , a) ∷ fs) other = if old ≡ⁿ o then ax a else foldedCite old fs other

-- How a line is cited: by its new number among the shown lines, or, folded,
-- by its axiom.
citeOf : List (Nat × String) -> List (Nat × ProofLine) -> Nat -> Cite
citeOf fs shown o = foldedCite o fs (num (newNumber o 1 shown))

isRule : Justification -> Bool
isRule (byAx _)             = false
isRule (byMP _ _)           = false
isRule (byGen _)            = false
isRule (byPC _)             = false
isRule byPremise            = false
isRule (byRule _ _ _ _ _ _) = true

-- The names a proof uses: the members of cands its lines mention (χ), and
-- the disjunctions of those (β), each in order of first mention, after acc.
usedChis : List Formula -> List (Nat × ProofLine) -> List Formula -> List Formula
usedChis cands []                              acc = acc
usedChis cands ((_ , proofLine A _ _ _) ∷ ols) acc =
  usedChis cands ols (Named.chisIn [] cands [] A acc)

usedBetas : List Formula -> List (Nat × ProofLine) -> List Formula -> List Formula
usedBetas cands []                              acc = acc
usedBetas cands ((_ , proofLine A _ _ _) ∷ ols) acc =
  usedBetas cands ols (Named.betasIn [] cands [] A acc)

pieceText : Letters -> List Formula -> List Formula -> Piece -> String
pieceText ls ns bs (txt s) = s
pieceText ls ns bs (fml A) = showLettered ls ns bs A
pieceText ls ns bs (thatIsNotAlways X) =
  thatIs (showLettered ls ns bs (¬ □ X)) ("¬ □ " <> Named.fm ls ns bs 30 X)
  where
    -- the formula as printed, and as written with ¬ □
    thatIs : String -> String -> String
    thatIs a b = if primStringEquality a b then "" else (", that is, " <> b)

noteText : Letters -> List Formula -> List Formula -> Note -> String
noteText ls ns bs []       = ""
noteText ls ns bs (x ∷ xs) = pieceText ls ns bs x <> noteText ls ns bs xs

-- The shown lines as printed: number, justification, formula and note.
printedOf : Letters -> List Formula -> List Formula -> (Nat -> Cite) -> Nat
         -> List (Nat × ProofLine) -> List Printed
printedOf ls ns bs c k []                              = []
printedOf ls ns bs c k ((o , proofLine A j p t) ∷ ols) =
  printed (showNat k) (justifText c j) (showLettered ls ns bs A) (noteText ls ns bs t) p
  ∷ printedOf ls ns bs c (suc k) ols

justWidth : List Printed -> Nat
justWidth []                         = zero
justWidth (printed _ j _ _ _ ∷ rs) = strLen j ⊔ justWidth rs

lineText : Nat -> Nat -> Printed -> String
lineText nw jw (printed k j f n p) =
  padL nw k <> "  " <> padR jw j <> "  " <> f
  <> (if strLen n ≡ⁿ 0 then "" else ("    -- " <> n))

headLines firstHead : String -> List String
headLines h = if strLen h ≡ⁿ 0 then [] else ("" ∷ h ∷ [])
firstHead h = if strLen h ≡ⁿ 0 then [] else (h ∷ [])

-- The lines, with the heading of each part where the part changes.
linesWithHeads : (Nat -> String) -> Nat -> Nat -> Nat -> List Printed -> List String
linesWithHeads hd prev nw jw []       = []
linesWithHeads hd prev nw jw (r ∷ rs) =
  (if Printed.part r ≡ⁿ prev then []
   else (if prev ≡ⁿ 0 then firstHead (hd (Printed.part r)) else headLines (hd (Printed.part r))))
  ++ lineText nw jw r ∷ linesWithHeads hd (Printed.part r) nw jw rs

------------------------------------------------------------------------
-- The table of names.  A set of states may come with its role in the
-- proof, as "the states removed by removals 1–2".

roleOf : Formula -> List (Formula × Note) -> Note
roleOf B []             = []
roleOf B ((F , t) ∷ rs) = if B ≡ᶠ F then t else roleOf B rs

nameLines : Nat -> List Formula -> List String
nameLines i []       = []
nameLines i (X ∷ Xs) = ("  χ" <> subscript i <> " := " <> showFormula X) ∷ nameLines (suc i) Xs

betaLines : List Formula -> List (Formula × Note) -> Nat -> List Formula -> List String
betaLines chis roles j []       = []
betaLines chis roles j (B ∷ Bs) =
  ("  β" <> subscript j <> " := " <> showFormulaNamed chis [] B <> roleText (roleOf B roles))
  ∷ betaLines chis roles (suc j) Bs
  where
    roleText : Note -> String
    roleText []       = ""
    roleText (x ∷ xs) = ",  " <> noteText [] chis [] (x ∷ xs)

-- With showChis the χ's are defined here; otherwise the proof's sketch
-- has shown them already.
namesBlock : Bool -> List (Formula × Note) -> List Formula -> List Formula -> List String
namesBlock true  roles []       bs       = []
namesBlock true  roles (X ∷ Xs) []       =
  "where each χᵢ is the characteristic formula of a state:"
  ∷ nameLines 1 (X ∷ Xs) ++ "" ∷ []
namesBlock true  roles (X ∷ Xs) (B ∷ Bs) =
  "where each χᵢ is the characteristic formula of a state, and each βⱼ a set of them:"
  ∷ nameLines 1 (X ∷ Xs) ++ betaLines (X ∷ Xs) roles 1 (B ∷ Bs) ++ "" ∷ []
namesBlock false roles chis     []       = []
namesBlock false roles chis     (B ∷ Bs) =
  "Sets of states the proof uses, each the disjunction of its members:"
  ∷ betaLines chis roles 1 (B ∷ Bs) ++ "" ∷ []

------------------------------------------------------------------------
-- The body: the lines that the root rests on, folded and renumbered.
-- Values used more than once are passed as arguments, which Agda's
-- evaluator shares, rather than bound in a where block, which it recomputes
-- at every use.

record Body : Set where
  constructor body
  field
    shown  : List (Nat × ProofLine)
    folded : List (Nat × String)

bodyWith : List (Nat × ProofLine) -> List (Nat × String) -> Body
bodyWith kept fs = body (filter (λ q -> ¬ᵇ isFolded fs (fst q)) kept) fs

bodyFrom : List (Nat × ProofLine) -> Body
bodyFrom kept = bodyWith kept (foldedAxioms kept)

bodyOf : ProofState × Nat -> Body
bodyOf (proofState n ls p , root) = bodyFrom (keptLines n ls (root ∷ []) [])

-- The justification column is as wide as its widest entry, at most 20.
capped : Nat -> Nat
capped w = if w ≤ⁿ 20 then w else 20

tableLines : (Nat -> String) -> Nat -> List Printed -> List String
tableLines hd nw table = linesWithHeads hd 0 nw (capped (justWidth table)) table

bodyLines : Letters -> List Formula -> List Formula -> (Nat -> String) -> Body -> List String
bodyLines ls ns bs hd (body shown fs) =
  tableLines hd (strLen (showNat (length shown))) (printedOf ls ns bs (citeOf fs shown) 1 shown)

------------------------------------------------------------------------
-- The appendix: each derived rule the body applies, derived once, at its
-- first use, with letters for what changes from use to use.

-- Whether the letters stand for different formulas, so that the entry
-- shows each by its letter.
distinctLetters : Letters -> Bool
distinctLetters []             = true
distinctLetters ((F , _) ∷ ls) = ¬ᵇ any (λ q -> F ≡ᶠ fst q) ls ∧ᵇ distinctLetters ls

lettersOf : Justification -> Letters
lettersOf (byAx _)              = []
lettersOf (byMP _ _)            = []
lettersOf (byGen _)             = []
lettersOf (byPC _)              = []
lettersOf byPremise             = []
lettersOf (byRule _ _ _ _ ls _) = ls

ruleOf : Justification -> String
ruleOf (byAx _)             = ""
ruleOf (byMP _ _)           = ""
ruleOf (byGen _)            = ""
ruleOf (byPC _)             = ""
ruleOf byPremise            = ""
ruleOf (byRule r _ _ _ _ _) = r

-- The use of r the appendix shows: the first whose letters are distinct,
-- else the first.
bestUse : String -> Nat × ProofLine -> List (Nat × ProofLine) -> Nat × ProofLine
bestUse r first ols = pick (filter good (first ∷ ols))
  where
    good : Nat × ProofLine -> Bool
    good q = primStringEquality r (ruleOf (ProofLine.justif (snd q)))
             ∧ᵇ distinctLetters (lettersOf (ProofLine.justif (snd q)))

    pick : List (Nat × ProofLine) -> Nat × ProofLine
    pick []      = first
    pick (q ∷ _) = q

mutual
  -- The first rule line of each rule, in order.
  firstUses : List String -> List (Nat × ProofLine) -> List (Nat × ProofLine)
  firstUses seen []              = []
  firstUses seen ((o , l) ∷ ols) = firstUse seen o l (ProofLine.justif l) ols

  firstUse : List String -> Nat -> ProofLine -> Justification -> List (Nat × ProofLine)
          -> List (Nat × ProofLine)
  firstUse seen o l (byAx _)             ols = firstUses seen ols
  firstUse seen o l (byMP _ _)           ols = firstUses seen ols
  firstUse seen o l (byGen _)            ols = firstUses seen ols
  firstUse seen o l (byPC _)             ols = firstUses seen ols
  firstUse seen o l byPremise            ols = firstUses seen ols
  firstUse seen o l (byRule r _ _ _ _ _) ols =
    if any (primStringEquality r) seen then firstUses seen ols
    else (bestUse r (o , l) ols ∷ firstUses (r ∷ seen) ols)


-- The premises, as lines the derivation of a use cites instead of proving.
seeded : List Formula -> ProofState -> ProofState
seeded []       s = s
seeded (F ∷ Fs) s = seeded Fs (fst (push F byPremise s))

appendixIntro : List String
appendixIntro =
  "The proof above applies a few derived rules over and over: that a promise"
  ∷ "carries over to the next state, the step from a state's transitions to"
  ∷ "where it can go next, the refutation of a sink or a block, and the joining"
  ∷ "of a removal to those before it.  Each is derived here once, at one of its"
  ∷ "uses, with letters for the formulas that change from use to use; every other"
  ∷ "use is the same derivation with other formulas.  The lines marked premise"
  ∷ "are what the rule is applied to, proved where the rule is used."
  ∷ []

-- An entry: the number of its numbered lines, and its text.
Entry : Set
Entry = Nat × List String

appendixEntry : List Formula -> List Formula -> List (Nat × ProofLine) -> Nat
             -> Justification -> List Entry
appendixEntry ns bs shown o (byRule r is d ps ls t) =
  entryOf (bodyOf (linearise d (seeded ps (proofState zero [] zero)))) ∷ []
  where
    whereText : Letters -> String
    whereText []       = ""
    whereText (q ∷ qs) =
      ", where " <> commaSep (map (λ l -> snd l <> " is " <> showFormulaNamed ns bs (fst l)) (q ∷ qs))

    entryOf : Body -> Entry
    entryOf b =
      length (Body.shown b)
      , "" ∷ ("Rule " <> ruleLabel r <> ":  " <> noteText ls ns bs t)
        ∷ ("Shown at its use in line " <> showNat (newNumber o 1 shown) <> whereText ls <> ":")
        ∷ bodyLines ls ns bs (λ _ -> "") b
appendixEntry ns bs shown o (byAx _)    = []
appendixEntry ns bs shown o (byMP _ _)  = []
appendixEntry ns bs shown o (byGen _)   = []
appendixEntry ns bs shown o (byPC _)    = []
appendixEntry ns bs shown o byPremise   = []

-- The appendix's entries, one per rule the shown lines apply.
appendixEntries : List Formula -> List Formula -> List (Nat × ProofLine) -> List Entry
appendixEntries ns bs shown =
  concatMap (λ q -> appendixEntry ns bs shown (fst q) (ProofLine.justif (snd q)))
            (firstUses [] shown)

appendixLines : List Entry -> List String
appendixLines []       = []
appendixLines (e ∷ es) =
  "" ∷ "Appendix: derived rules" ∷ appendixIntro ++ concatMap snd (e ∷ es)

-- n things, as "1 line" or "3 lines"
plural : Nat -> String -> String
plural n w = showNat n <> " " <> w <> (if n ≡ⁿ 1 then "" else "s")

total : List Nat -> Nat
total []       = 0
total (n ∷ ns) = n + total ns

-- How long a proof is: its numbered lines, and those of its appendix.
sizeLine : Nat -> List Entry -> String
sizeLine n []       = "Size: " <> plural n "line" <> "."
sizeLine n (e ∷ es) =
  "Size: " <> plural n "line" <> " in the proof, and " <> plural m "line"
  <> " in the appendix deriving its " <> plural (length (e ∷ es)) "rule"
  <> " (" <> showNat (n + m) <> " in all)."
  where
    m : Nat
    m = total (map fst (e ∷ es))

-- The name of the axiom, when the lines are one axiom instance.
soleAxiom : List (Nat × ProofLine) -> List String
soleAxiom []           = []
soleAxiom (q ∷ [])     = axiomOf (ProofLine.justif (snd q))
  where
    axiomOf : Justification -> List String
    axiomOf (byAx s)               = s ∷ []
    axiomOf (byMP _ _)             = []
    axiomOf (byGen _)              = []
    axiomOf (byPC _)               = []
    axiomOf byPremise              = []
    axiomOf (byRule _ _ _ _ _ _)   = []
soleAxiom (q ∷ r ∷ qs) = []

unnoted : Body -> Body
unnoted (body shown fs) =
  body (map (λ q -> fst q , record (snd q) { note = [] }) shown) fs

------------------------------------------------------------------------
-- A whole printed proof of A: the sketch, the names, the body under its
-- headings, and the appendix.  cands are the formulas that may be named χ,
-- extra those named first, in order (the states of the sketch); roles say
-- what sets of states are; top and hd are given the names.

proofText : Bool -> List Formula -> List Formula -> Bool -> List (Formula × Note)
         -> (List Formula -> List Formula -> List String)
         -> (List Formula -> List Formula -> Nat -> String)
         -> Formula -> ProofState × Nat -> List String
proofText sized cands extra showChis roles top hd A laid = withBody (bodyOf laid)
  where
    withEntries : Body -> List Formula -> List Formula -> List Entry -> List String
    withEntries b chis bs es =
      ("⊢ " <> showFormula A) ∷ ""
      ∷ (if sized then (sizeLine (length (Body.shown b)) es ∷ "" ∷ []) else [])
      ++ bySole (if sized then soleAxiom (Body.shown b) else [])
      where
        -- an axiom instance needs no sketch, headings or notes
        bySole : List String -> List String
        bySole []      = top chis bs ++ namesBlock showChis roles chis bs
                         ++ bodyLines [] chis bs (hd chis bs) b
                         ++ appendixLines es
        bySole (s ∷ _) = ("It is an instance of the axiom " <> s <> ", so its proof is that line.")
                         ∷ "" ∷ bodyLines [] chis bs (λ _ -> "") (unnoted b)

    withNames : Body -> List Formula -> List Formula -> List String
    withNames b chis bs = withEntries b chis bs (appendixEntries chis bs (Body.shown b))

    withBody : Body -> List String
    withBody b = withNames b (usedChis cands (Body.shown b) extra)
                             (usedBetas cands (Body.shown b) [])

-- The flat print: the derivation in its own order, one part, no headings.
flatLines : Bool -> List Formula -> {A : Formula} -> ⊢ A -> List String
flatLines sized cands {A} d =
  proofText sized cands [] true [] (λ _ _ -> []) (λ _ _ _ -> "") A
            (linearise d (proofState zero [] zero))

proofLines : {A : Formula} -> ⊢ A -> List String
proofLines d = flatLines false [] d

renderDeriv : {A : Formula} -> ⊢ A -> String
renderDeriv d = unlines (proofLines d)

------------------------------------------------------------------------
-- The organised print: the parts of an outline (LTL.9-Display.Outline)
-- in order, each under its heading, after a sketch of the argument in
-- terms of states.  A derivation that applies a derived rule is one line,
-- citing the rule's premises; so is a transition whose derivation has more
-- than a dozen nodes.

setPart : Nat -> ProofState -> ProofState
setPart k (proofState n ls p) = proofState n ls k

keepNote : Note -> Note -> Note
keepNote []       t = t
keepNote (x ∷ xs) t = x ∷ xs

-- Give line i the note t, unless it has one.
noteLine : Nat -> Note -> Nat -> List ProofLine -> List ProofLine
noteLine i t zero    ls                       = ls
noteLine i t (suc n) []                       = []
noteLine i t (suc n) (proofLine A j p o ∷ ls) =
  if i ≡ⁿ suc n then (proofLine A j p (keepNote o t) ∷ ls)
                 else (proofLine A j p o ∷ noteLine i t n ls)

withNote : Note -> ProofState × Nat -> ProofState
withNote t (proofState n ls p , i) = proofState n (noteLine i t n ls) p

foundNumber : Found -> Nat
foundNumber notFound    = zero
foundNumber (foundAt i) = i

lineIn : ProofState -> Formula -> Nat
lineIn (proofState n ls p) F = foundNumber (findLine F n ls)

-- A use of the rule r, citing the lines of its premises ps.
pushRule : String -> List Formula -> {A : Formula} -> ⊢ A -> Letters -> Note
        -> ProofState -> ProofState × Nat
pushRule r ps {A} d ls t s = push A (byRule r (map (lineIn s) ps) d ps ls t) s

ruleName : Rule -> String
ruleName stepRule        = "step"
ruleName sinkRule        = "sink"
ruleName sinkUnderRule   = "sink-D"
ruleName blockRule       = "block"
ruleName blockUnderRule  = "block-D"
ruleName joinRule        = "join"
ruleName joinUnderRule   = "join-D"

ruleTitle : Rule -> Note
ruleTitle stepRule        =
  txt "from the transitions of a state χ (what it demands of the next state) and the state condition, χ ⇒ ○ T, for any T that the disjunction of χ's successors implies" ∷ []
ruleTitle sinkRule        =
  txt "from χ ⇒ ○ ⊥ infer ¬ χ: no model has an instant without a next one" ∷ []
ruleTitle sinkUnderRule   =
  txt "from χ ⇒ ○ (¬ D ⇒ ⊥) infer □ ¬ D ⇒ ¬ χ" ∷ []
ruleTitle blockRule       =
  txt "if every state of C steps into C, and each implies X and ¬ □ X, infer ¬ C: by (Ind), C ⇒ □ C, so C ⇒ □ X" ∷ []
ruleTitle blockUnderRule  =
  txt "if every state of C steps into C or D, and each implies X and ¬ □ X, infer □ ¬ D ⇒ ¬ C" ∷ []
ruleTitle joinRule        =
  txt "from ¬ C and □ ¬ D infer □ ¬ E, where E is the disjunction of the states of C and of D" ∷ []
ruleTitle joinUnderRule   =
  txt "from □ ¬ D ⇒ ¬ C and □ ¬ D infer □ ¬ E, where E is the disjunction of the states of C and of D" ∷ []

transitionRule : TransitionKind -> String
transitionRule (aboutNext _)     = "next"
transitionRule (boxHeld _)       = "keep □"
transitionRule (boxFailed _)     = "keep ¬□"
transitionRule (untilHeld _ _)   = "keep U"
transitionRule (untilFailed _ _) = "keep ¬U"

layItem : Item -> ProofState -> ProofState
layItem (item plain t F d)         s = withNote t (linearise d s)
layItem (item (transition k) t F d) s =
  if 12 <ⁿ derivSize d
    then withNote t (pushRule (transitionRule k) [] d (transitionLetters k) (transitionWords k) s)
    else withNote t (linearise d s)
layItem (item (rule r ps ls) t F d) s = withNote t (pushRule (ruleName r) ps d ls (ruleTitle r) s)

layItems : List Item -> ProofState -> ProofState
layItems []       s = s
layItems (i ∷ is) s = layItems is (layItem i s)

module _ (P : Formula) where

  laySections : Nat -> List (Section P) -> ProofState -> ProofState
  laySections k []                   s = s
  laySections k (section h is ∷ ss) s = laySections (suc k) ss (layItems is (setPart k s))

  -- ¬ A, without a double negation
  negF : Formula -> Formula
  negF (var n) = ¬ var n
  negF ⊤       = ¬ ⊤
  negF ⊥       = ¬ ⊥
  negF (¬ A)   = A
  negF (A ⇒ B) = ¬ (A ⇒ B)
  negF (A ∧ B) = ¬ (A ∧ B)
  negF (A ∨ B) = ¬ (A ∨ B)
  negF (○ A)   = ¬ ○ A
  negF (□ A)   = ¬ □ A
  negF (A U B) = ¬ (A U B)

  -- Why a removal goes, in words.
  sentence : List (Val P) -> RemovalNote P -> Note
  sentence us n = byWhy why
    where
      open RemovalNote n

      one : Bool
      one = length states ≡ⁿ 1

      moves : String
      moves =
        if one then (if outright then " steps only to itself"
                     else " steps only to itself (or to removed states)")
        else (if outright then " step only among themselves"
              else " step only among themselves (or to removed states)")

      promise : Eventuality -> Note
      promise (ev□ A)   = fml (¬ □ A) ∷ []
      promise (evU A B) = fml (A U B) ∷ []

      byWhy : Why P -> Note
      byWhy isSink       =
        if outright then (statesNote P (inOrder P us states) ++ txt " has no successor, so it cannot start a model" ∷ [])
        else (txt "every successor of " ∷ statesNote P (inOrder P us states)
              ++ txt " has been removed, so it cannot start a model" ∷ [])
      byWhy (promises e) =
        statesNote P (inOrder P us states) ++ txt moves ∷ txt ", and " ∷ fml holds
        ∷ txt (if one then " holds in it; yet it promises " else " holds in each; yet they promise ")
        ∷ promise e ++ txt ", which needs " ∷ fml (negF holds) ∷ txt " at some point" ∷ []

  -- The same, short, for a heading.
  headline : List (Val P) -> RemovalNote P -> Note
  headline us n = byWhy (RemovalNote.why n)
    where
      byWhy : Why P -> Note
      byWhy isSink       = statesNote P (inOrder P us (RemovalNote.states n)) ++ txt ", a sink" ∷ []
      byWhy (promises e) =
        statesNote P (inOrder P us (RemovalNote.states n)) ++ txt ", a block where " ∷ fml (RemovalNote.holds n)
        ∷ txt " always holds" ∷ []

  headingText : List (Val P) -> List Formula -> List Formula -> Heading P -> String
  headingText us ns bs stateConditionH = "The state condition: what every state satisfies"
  headingText us ns bs transitionsH    = "Transitions: what each state demands of the next"
  headingText us ns bs (removalH k n)  =
    "Removal " <> showNat k <> ": " <> noteText [] ns bs (headline us n)
  headingText us ns bs conclusionH     = "Conclusion"

  -- What the sets of states are: the successors of a state, the states of
  -- a removal, and those removed so far.  as is allStates, passed in so
  -- that it is computed once and not once per state.
  roles : List (Val P) -> List (Val P) -> List (RemovalNote P) -> List (Formula × Note)
  roles as us rs = removalRoles 1 rs ++ map succRole us
    where
      succRole : Val P -> Formula × Note
      succRole v = beta P (outs P as v) , txt "the successors of " ∷ fml (chi P v) ∷ []

      removalRoles : Nat -> List (RemovalNote P) -> List (Formula × Note)
      removalRoles k []       = []
      removalRoles k (n ∷ ns) =
        (beta P (RemovalNote.states n) , txt ("the states of removal " <> showNat k) ∷ [])
        ∷ (beta P (RemovalNote.states n ++ RemovalNote.before n)
          , txt (if k ≡ⁿ 1 then "the states of removal 1"
                 else ("the states removed by removals 1–" <> showNat k)) ∷ [])
        ∷ removalRoles (suc k) ns

  ----------------------------------------------------------------------
  -- The sketch: the states as a table of the atoms they tell apart, where
  -- each can step, and why each removal goes.  As for roles, as is
  -- allStates, passed in.

  agreeAll : List (Val P) -> Formula -> Bool
  agreeAll []       A = true
  agreeAll (v ∷ vs) A = all (λ w -> holdsIn P w A ⇔ᵇ holdsIn P v A) vs

  mark : Bool -> String
  mark true  = "✓"
  mark false = "✗"

  tableRows : List Formula -> List Formula -> List (Val P) -> List String
  tableRows ns cols []       = []
  tableRows ns cols (v ∷ vs) =
    ("  " <> padR 4 (showFormulaNamed ns [] (chi P v))
     <> concatS (map (λ A -> "   " <> padR (strLen (showFormula A)) (mark (holdsIn P v A))) cols))
    ∷ tableRows ns cols vs

  stepLines : List Formula -> List (Val P) -> List (Val P) -> List String
  stepLines ns as []       = []
  stepLines ns as (v ∷ vs) =
    ("  " <> padR 4 (showFormulaNamed ns [] (chi P v)) <> " →  "
     <> succText (outs P as v))
    ∷ stepLines ns as vs
    where
      succText : List (Val P) -> String
      succText []       = "nothing"
      succText (w ∷ ws) = noteText [] ns [] (statesNote P (w ∷ ws))

  sentenceLines : List (Val P) -> List Formula -> List Formula -> Nat -> List (RemovalNote P)
               -> List String
  sentenceLines us ns bs k []       = []
  sentenceLines us ns bs k (n ∷ rs) =
    ("  " <> showNat k <> ". " <> noteText [] ns bs (sentence us n)) ∷ sentenceLines us ns bs (suc k) rs

  sketch : List (Val P) -> List (Val P) -> List (RemovalNote P) -> List Formula -> List Formula -> List String
  sketch as []         rs ns bs =
    ("No state contains " <> showFormula P <> ": it contradicts the state condition,")
    ∷ "the propositional facts every state satisfies.  So the derivation below is"
    ∷ "propositional: the state condition, and its consequence." ∷ "" ∷ []
  sketch as (v ∷ us) rs ns bs =
    ("Suppose some model satisfies " <> showFormula P <> ".  Its first instant")
    ∷ "satisfies a state containing it, and each later instant a successor of"
    ∷ ("the state before; so every instant satisfies "
       <> (if length (v ∷ us) ≡ⁿ 1 then "this state:" else "one of these states:"))
    ∷ ""
    ∷ table cols
    ++ ""
    ∷ "Where each state can go at the next instant (its successors):"
    ∷ stepLines ns as (v ∷ us)
    ++ ""
    ∷ "None of them can start a model.  In the order the proof removes them:"
    ∷ sentenceLines (v ∷ us) ns bs 1 rs
    ++ ""
    ∷ ("So no model satisfies " <> showFormula P <> ", and " <> showFormula (negF P) <> " is valid.")
    ∷ "The derivation below proves each step; χᵢ names the state of row i."
    ∷ "" ∷ []
    where
      cols : List Formula
      cols = filter (λ A -> ¬ᵇ agreeAll (v ∷ us) A) (atoms P)

      commonText : String
      commonText =
        commaSep (map (λ B -> showFormula (lit B (holdsIn P v B))) (filter (agreeAll (v ∷ us)) (atoms P)))

      -- one state: its literals; more: the atoms that tell them apart
      table : List Formula -> List String
      table []       = ("  " <> showFormulaNamed ns [] (chi P v) <> ", which contains " <> commonText) ∷ []
      table (A ∷ As) =
        ("  " <> padR 4 "" <> concatS (map (λ B -> "   " <> showFormula B) (A ∷ As)))
        ∷ tableRows ns (A ∷ As) (v ∷ us)
        ++ (if strLen commonText ≡ⁿ 0 then []
            else (("  and every state also contains " <> commonText) ∷ []))

rootOf : Formula -> ProofState -> Nat
rootOf A s = lineIn s A

-- The organised proof of Q from a certificate for Ust (¬ Q).  The removals'
-- notes and the conclusion come from one fold of the certificate
-- (certTraced), and the state list allStates is named once and passed to the
-- sketch and the roles, which list each state's successors.
organisedLines : (Q : Formula) -> Cert (¬ Q) (evPreds (¬ Q)) (Ust (¬ Q)) -> List String
organisedLines Q c = withTraced (certTraced (¬ Q) c)
  where
    withLaid : List (Val (¬ Q)) -> List (Val (¬ Q)) -> List (RemovalNote (¬ Q)) -> List (Section (¬ Q))
            -> ProofState -> List String
    withLaid as us rs secs laid =
      proofText true (map (chi (¬ Q)) us) (map (chi (¬ Q)) us) false (roles (¬ Q) as us rs)
                (sketch (¬ Q) as us rs)
                (λ ns bs k -> headingText (¬ Q) us ns bs
                                (nth (map Section.heading secs) (k ∸ 1) conclusionH))
                Q (laid , rootOf Q laid)

    withSections : List (Val (¬ Q)) -> List (Val (¬ Q)) -> List (RemovalNote (¬ Q)) -> List (Section (¬ Q))
                -> List String
    withSections as us rs secs =
      withLaid as us rs secs (laySections (¬ Q) 1 secs (proofState zero [] zero))

    withTrace : List (Val (¬ Q)) -> List (Val (¬ Q)) -> List (RemovalNote (¬ Q)) -> ⊢ Q -> List String
    withTrace as us rs d = withSections as us rs (parts (¬ Q) us rs Q d)

    withTraced : Known (¬ Q) [] × List (RemovalNote (¬ Q)) -> List String
    withTraced t = withTrace (allStates (¬ Q)) (Ust (¬ Q)) (snd t) (provableKnown Q (fst t))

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
    viaCert (inl f) = flatLines true (map (chi (¬ Q)) (Ust (¬ Q))) d
resultLines Q (inr c) = cmLines Q c

-- The flat print: the derivation in its own order, still with names.
flatResultLines : (Q : Formula) -> ⊢ Q ⊎ Countermodel Q -> List String
flatResultLines Q (inl d) = flatLines true (map (chi (¬ Q)) (Ust (¬ Q))) d
flatResultLines Q (inr c) = cmLines Q c

-- one String per line: what plain C-c C-n displays best
proveLines : Formula -> List String
proveLines Q = fromSearch (sccGraph (¬ Q))
  where
    -- Either answer is printed from the search's result, without running
    -- the search again for decide: a certificate as the organised proof, a
    -- fair component as the countermodel decide builds from it.
    fromSearch : FairIn (¬ Q) (evPreds (¬ Q)) (Ust (¬ Q)) ⊎ Cert (¬ Q) (evPreds (¬ Q)) (Ust (¬ Q))
              -> List String
    fromSearch (inr c) = organisedLines Q c
    fromSearch (inl f) = cmLines Q (fairCountermodel Q f)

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
