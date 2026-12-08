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
--   prove Q          renders decide Q, naming the characteristic formula of
--                    each state the proof mentions χᵢ.
--   proveLines Q     prove Q as one String per line.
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
open import Agda.Builtin.String public using (String)
open import Agda.Builtin.String
  using (primStringAppend; primShowNat; primStringToList; primStringFromList)
open import Agda.Builtin.Char using (primCharToNat; primNatToChar)
-- Line numbers are compared by the builtin test, which takes one step,
-- where ≡ⁿ walks the numbers down.
open import Agda.Builtin.Nat using () renaming (_==_ to _==ⁿ_)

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

-- The 1-based position of A among the formulas Xs, or 0 if it is not one.
position : Formula -> Nat -> List Formula -> Nat
position A i []       = zero
position A i (X ∷ Xs) = if A ≡ᶠ X then i else position A (suc i) Xs

-- The printer, with the formulas ns printed by name: the i-th as χᵢ.  Only
-- a conjunction is looked up, so a formula with one literal keeps its text.

module Named (ns : List Formula) where

  nameIndex : Formula -> Nat
  nameIndex (var n) = zero
  nameIndex ⊤       = zero
  nameIndex ⊥       = zero
  nameIndex (¬ A)   = zero
  nameIndex (A ⇒ B) = zero
  nameIndex (A ∧ B) = position (A ∧ B) 1 ns
  nameIndex (A ∨ B) = zero
  nameIndex (○ A)   = zero
  nameIndex (□ A)   = zero
  nameIndex (A U B) = zero

  -- The named formulas A mentions, left to right, added to acc unless there.

  mutual
    namesIn : Formula -> List Formula -> List Formula
    namesIn A acc = namesAt A (nameIndex A) acc

    namesAt : Formula -> Nat -> List Formula -> List Formula
    namesAt A zero    acc = namesBelow A acc
    namesAt A (suc i) acc = if any (A ≡ᶠ_) acc then acc else acc ++ A ∷ []

    namesBelow : Formula -> List Formula -> List Formula
    namesBelow (var n) acc = acc
    namesBelow ⊤       acc = acc
    namesBelow ⊥       acc = acc
    namesBelow (¬ A)   acc = namesIn A acc
    namesBelow (A ⇒ B) acc = namesIn B (namesIn A acc)
    namesBelow (A ∧ B) acc = namesIn B (namesIn A acc)
    namesBelow (A ∨ B) acc = namesIn B (namesIn A acc)
    namesBelow (○ A)   acc = namesIn A acc
    namesBelow (□ A)   acc = namesIn A acc
    namesBelow (A U B) acc = namesIn B (namesIn A acc)

  mutual
    fm : Nat -> Formula -> String
    fm c A = fmAt c A (nameIndex A)

    -- A named formula is printed as its name; anything else by its shape.
    fmAt : Nat -> Formula -> Nat -> String
    fmAt c A zero    = fmShape c A
    fmAt c A (suc i) = "χ" <> subscript (suc i)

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
showFormula = Named.fm [] 0

-- The formula with the formulas ns printed by name.
showFormulaNamed : List Formula -> Formula -> String
showFormulaNamed ns = Named.fm ns 0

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
  byAx  : String -> Justification
  byMP  : Nat -> Nat -> Justification
  byGen : Nat -> Justification
  byPC  : List Nat -> Justification

record ProofLine : Set where
  constructor proofLine
  field
    formula : Formula
    justif  : Justification

record ProofState : Set where
  constructor proofState
  field
    count : Nat              -- the number of lines so far
    lines : List ProofLine   -- the lines, newest first

data Found : Set where
  notFound : Found
  foundAt  : Nat -> Found

-- the line proving A, searching lines n, n-1, ..., 1
findLine : Formula -> Nat -> List ProofLine -> Found
findLine A zero    ls                   = notFound
findLine A (suc n) []                   = notFound
findLine A (suc n) (proofLine B j ∷ ls) =
  if A ≡ᶠ B then foundAt (suc n) else findLine A n ls

pushFound : Formula -> Justification -> Nat -> List ProofLine -> Found -> ProofState × Nat
pushFound A j n ls (foundAt i) = proofState n ls , i
pushFound A j n ls notFound    = proofState (suc n) (proofLine A j ∷ ls) , suc n

-- Add A as a new line, unless an earlier line already proves it; either way
-- return the number of the line that proves A.

push : Formula -> Justification -> ProofState -> ProofState × Nat
push A j (proofState n ls) = pushFound A j n ls (findLine A n ls)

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
  linearise {A} d (proofState n ls) = linFound d (proofState n ls) (findLine A n ls)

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

justifStr : Justification -> String
justifStr (byAx s)   = s
justifStr (byMP i j) = "MP " <> showNat i <> ", " <> showNat j
justifStr (byGen i)  = "Gen " <> showNat i
justifStr (byPC [])  = "PC"
justifStr (byPC (i ∷ is)) = "PC " <> commaSep (map showNat (i ∷ is))

-- one printed line of a proof; printedRev lists them oldest first
record Printed : Set where
  constructor printed
  field
    number  : String
    justif  : String
    formula : String

-- Only the lines the conclusion rests on are printed: walking from the
-- newest line down, a line is kept when a kept line cites it, starting from
-- the line that proves the conclusion.  A pc chain can lay out a premise
-- and then find its conclusion proved already; such a premise, and anything
-- proved after the conclusion, goes.  The kept lines are numbered afresh.

cites : Justification -> List Nat
cites (byAx _)   = []
cites (byMP i j) = i ∷ j ∷ []
cites (byGen i)  = i ∷ []
cites (byPC is)  = is

-- The kept lines with their old numbers, oldest first: n is the number of
-- the newest line still to look at.
keptLines : Nat -> List ProofLine -> List Nat -> List (Nat × ProofLine)
         -> List (Nat × ProofLine)
keptLines zero    ls       need acc = acc
keptLines (suc n) []       need acc = acc
keptLines (suc n) (l ∷ ls) need acc =
  if any (suc n ==ⁿ_) need
     then keptLines n ls (cites (ProofLine.justif l) ++ need) ((suc n , l) ∷ acc)
     else keptLines n ls need acc

-- The new number of the line numbered old, counting the kept lines from k.
newNumber : Nat -> Nat -> List (Nat × ProofLine) -> Nat
newNumber old k []              = zero
newNumber old k ((o , _) ∷ ols) = if old ==ⁿ o then k else newNumber old (suc k) ols

renumber : List (Nat × ProofLine) -> Justification -> Justification
renumber kept (byAx s)   = byAx s
renumber kept (byMP i j) = byMP (newNumber i 1 kept) (newNumber j 1 kept)
renumber kept (byGen i)  = byGen (newNumber i 1 kept)
renumber kept (byPC is)  = byPC (map (λ i -> newNumber i 1 kept) is)

printedKept : List Formula -> List (Nat × ProofLine) -> Nat -> List (Nat × ProofLine)
           -> List Printed
printedKept ns kept k []                          = []
printedKept ns kept k ((_ , proofLine A j) ∷ ols) =
  printed (showNat k) (justifStr (renumber kept j)) (showFormulaNamed ns A)
  ∷ printedKept ns kept (suc k) ols

justWidth : List Printed -> Nat
justWidth []                   = zero
justWidth (printed _ j _ ∷ rs) = strLen j ⊔ justWidth rs

printedLines : Nat -> Nat -> List Printed -> List String
printedLines nw jw []                   = []
printedLines nw jw (printed k j f ∷ rs) =
  (padL nw k <> "  " <> padR jw j <> "  " <> f) ∷ printedLines nw jw rs

-- The names, one line each:  χᵢ := the i-th formula.
nameLines : Nat -> List Formula -> List String
nameLines i []       = []
nameLines i (X ∷ Xs) = ("  χ" <> subscript i <> " := " <> showFormula X) ∷ nameLines (suc i) Xs

namesBlock : List Formula -> List String
namesBlock []       = []
namesBlock (X ∷ Xs) =
  "where each χᵢ is the characteristic formula of a state:" ∷ nameLines 1 (X ∷ Xs) ++ "" ∷ []

-- The formulas of ns the kept lines mention, in order of first mention.
usedNames : List Formula -> List (Nat × ProofLine) -> List Formula -> List Formula
usedNames ns []                          acc = acc
usedNames ns ((_ , proofLine A _) ∷ ols) acc = usedNames ns ols (Named.namesIn ns A acc)

-- The proof: the kept lines, and a name for each formula of ns they
-- mention, numbered by first mention.
stateLines : List Formula -> Formula -> ProofState × Nat -> List String
stateLines ns A (proofState n ls , root) =
  ("⊢ " <> showFormula A) ∷ "" ∷
  namesBlock used ++ printedLines (strLen (showNat (length kept))) justCol table
  where
    kept : List (Nat × ProofLine)
    kept = keptLines n ls (root ∷ []) []

    used : List Formula
    used = usedNames ns kept []

    table : List Printed
    table = printedKept used kept 1 kept

    -- The justification column, at most 14 wide: a PC line citing many
    -- lines pushes its own formula right instead of every line's.
    justCol : Nat
    justCol = if justWidth table ≤ⁿ 14 then justWidth table else 14

-- The proof, with the formulas ns printed by name.
proofLinesNamed : {A : Formula} -> List Formula -> ⊢ A -> List String
proofLinesNamed {A} ns d = stateLines ns A (linearise d (proofState zero []))

proofLines : {A : Formula} -> ⊢ A -> List String
proofLines d = proofLinesNamed [] d

renderDeriv : {A : Formula} -> ⊢ A -> String
renderDeriv d = unlines (proofLines d)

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

resultLines : (Q : Formula) -> ⊢ Q ⊎ Countermodel Q
           -> List String
resultLines Q (inl d) = proofLinesNamed (map (chi (¬ Q)) (Ust (¬ Q))) d
resultLines Q (inr c) = cmLines Q c

-- one String per line: what plain C-c C-n displays best
proveLines : Formula -> List String
proveLines Q = resultLines Q (decide Q)

prove : Formula -> String
prove Q = unlines (proveLines Q)

proveTree : Nat -> Formula -> String
proveTree n Q = go (decide Q)
  where
    go : ⊢ Q ⊎ Countermodel Q -> String
    go (inl d) = renderTree n d
    go (inr c) = renderCM Q c
