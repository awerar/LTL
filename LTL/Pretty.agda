{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.Pretty -- the procedure's answers as readable text.
--
--   renderDeriv d    a numbered Hilbert-style proof: each line an axiom
--                    instance, or obtained by MP or Gen from earlier lines
--                    cited by number.  A formula already proved is cited
--                    again, not proved twice.
--   renderTree n d   the derivation tree, indented, to depth n.
--   renderCM Q c     the lasso countermodel: the variables true at each time
--                    point of the prefix and of the loop.
--
--   prove Q          renders decide Q.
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
open import Agda.Builtin.String using (primStringAppend; primShowNat; primStringToList)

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

mutual
  fm : Nat -> Formula -> String
  fm c (var n) = showVar n
  fm c ⊤       = "⊤"
  fm c ⊥       = "⊥"
  fm c (¬ A)   = fmNot c A
  fm c (A ⇒ B) = impS c (fm 21 A) (fm 20 B)
  fm c (A ∧ B) = fmAnd c A B
  fm c (A ∨ B) = orS c (fm 22 A) (fm 21 B)
  fm c (○ A)   = paren c 30 ("○ " <> fm 30 A)
  fm c (□ A)   = paren c 30 ("□ " <> fm 30 A)
  fm c (A U B) = untilS c (fm 26 A) (fm 25 B)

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
showFormula = fm 0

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
-- line of the implication (d) and j that of its antecedent (e).

data Justification : Set where
  byAx  : String -> Justification
  byMP  : Nat -> Nat -> Justification
  byGen : Nat -> Justification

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

-- The last step of MP: the implication is line i and the antecedent has just
-- been laid out as line j, so B follows by MP i, j.  linGen is the same for
-- Gen, after its premise.

linMP2 : Formula -> Nat -> ProofState × Nat -> ProofState × Nat
linMP2 B i (s , j) = push B (byMP i j) s

linGen : Formula -> ProofState × Nat -> ProofState × Nat
linGen A (s , i) = push A (byGen i) s

mutual
  linearise : {A : Formula} -> ⊢ A -> ProofState -> ProofState × Nat
  linearise {A} d (proofState n ls) = linFound d (proofState n ls) (findLine A n ls)

  linFound : {A : Formula} -> ⊢ A -> ProofState -> Found -> ProofState × Nat
  linFound d s (foundAt i) = s , i
  linFound d s notFound    = linNew d s

  linNew : {A : Formula} -> ⊢ A -> ProofState -> ProofState × Nat
  linNew {A} (mp d e) s = linMP A (linearise d s) e
  linNew {A} (gen d)  s = linGen A (linearise d s)
  linNew {A} d@k□     s = push A (byAx (axName d)) s
  linNew {A} d@k○     s = push A (byAx (axName d)) s
  linNew {A} d@exp    s = push A (byAx (axName d)) s
  linNew {A} d@ind    s = push A (byAx (axName d)) s
  linNew {A} d@lin    s = push A (byAx (axName d)) s
  linNew {A} d@uexp   s = push A (byAx (axName d)) s
  linNew {A} d@uev    s = push A (byAx (axName d)) s
  linNew {A} d@(pc e) s = push A (byAx (axName d)) s

  linMP : (B : Formula) {A : Formula} -> ProofState × Nat -> ⊢ A
       -> ProofState × Nat
  linMP B (s , i) e = linMP2 B i (linearise e s)

justifStr : Justification -> String
justifStr (byAx s)   = s
justifStr (byMP i j) = "MP " <> showNat i <> ", " <> showNat j
justifStr (byGen i)  = "Gen " <> showNat i

-- one printed line of a proof; printedRev lists them oldest first
record Printed : Set where
  constructor printed
  field
    number  : String
    justif  : String
    formula : String

printedRev : Nat -> List ProofLine -> List Printed -> List Printed
printedRev n       []                   acc = acc
printedRev zero    (proofLine A j ∷ ls) acc = acc
printedRev (suc n) (proofLine A j ∷ ls) acc =
  printedRev n ls (printed (showNat (suc n)) (justifStr j) (showFormula A) ∷ acc)

justWidth : List Printed -> Nat
justWidth []                   = zero
justWidth (printed _ j _ ∷ rs) = strLen j ⊔ justWidth rs

printedLines : Nat -> Nat -> List Printed -> List String
printedLines nw jw []                   = []
printedLines nw jw (printed k j f ∷ rs) =
  (padL nw k <> "  " <> padR jw j <> "  " <> f) ∷ printedLines nw jw rs

stateLines : Formula -> ProofState -> List String
stateLines A (proofState n ls) =
  ("⊢ " <> showFormula A) ∷ "" ∷ printedLines (strLen (showNat n)) (justWidth table) table
  where
    table : List Printed
    table = printedRev n ls []

proofLines : {A : Formula} -> ⊢ A -> List String
proofLines {A} d = stateLines A (fst (linearise d (proofState zero [])))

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
resultLines Q (inl d) = proofLines d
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
