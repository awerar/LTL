{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.8-Procedures.Outline -- a derivation of Q, cut into the parts a
-- reader follows: the state condition, the transition facts, one part per
-- removal of the certificate (its step lemmas, aimed where the removal needs
-- them, and its refutation), and the conclusion.  Each part lists the
-- derivations it proves, with a note in words on what each is.  A
-- derivation that applies one of the proof's recurring derived rules (Rule)
-- is listed with that rule and its premises, so LTL.Pretty can print it as
-- one line and derive the rule once, in an appendix.
--
-- Off the proof path: nothing here is used by decideCorrect.  The pieces
-- are the very derivations decide Q is built from (the same certificate,
-- step lemmas and facts), merged as decide Q is (mergePC), so the
-- conclusion's lines cite them.  A refutation, which the print derives
-- only in the appendix, is left unmerged there, so it cites the premises
-- its rule names.

module LTL.8-Procedures.Outline where

open import LTL.8-Procedures.Everything
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- Notes: words and formulas in turn, as "¬ □ p carries over while p holds".

data Piece : Set where
  txt     : String -> Piece
  fml     : Formula -> Piece
  -- ", that is, ¬ □ X", where ¬ □ X is printed otherwise (◇ □ ¬ p for X = ◇ p)
  thatIsNotAlways : Formula -> Piece

Note : Set
Note = List Piece

-- A formula a rule's appendix entry writes as a letter, as C for a block.
Letters : Set
Letters = List (Formula × String)

-- The derived rules the proof applies over and over.  A removal refuted
-- with no hypothesis uses the plain rule; one refuted under the hypothesis
-- □ ¬ D, D the states removed before it, the rule "under D".
data Rule : Set where
  stepRule                 : Rule   -- χ ⇒ ○ T from χ's facts
  sinkRule sinkUnderRule   : Rule   -- ¬ χ, □ ¬ D ⇒ ¬ χ
  blockRule blockUnderRule : Rule   -- ¬ C, □ ¬ D ⇒ ¬ C
  joinRule joinUnderRule   : Rule   -- □ ¬ E, from ¬ C, resp. □ ¬ D ⇒ ¬ C, and □ ¬ D

-- What a derivation in an outline is.
data Role : Set where
  plain : Role
  fact  : FactKind -> Role                          -- a transition fact
  rule  : Rule -> List Formula -> Letters -> Role   -- with its premises

record Item : Set where
  constructor item
  field
    role    : Role
    note    : Note
    formula : Formula
    proof   : ⊢ formula

data Heading (P : Formula) : Set where
  stateConditionH factsH conclusionH : Heading P
  removalH : Nat -> RemovalNote P -> Heading P

record Section (P : Formula) : Set where
  constructor section
  field
    heading : Heading P
    items   : List Item

------------------------------------------------------------------------
-- Transition facts.

-- What a transition fact says, in words.
factWords : FactKind -> Note
factWords (aboutNext B)     = txt "what " ∷ fml (○ B) ∷ txt " says of the next state" ∷ []
factWords (boxHeld A)       = fml (□ A) ∷ txt " carries over to the next state" ∷ []
factWords (boxFailed A)     =
  fml (¬ □ A) ∷ txt " carries over while " ∷ fml A ∷ txt " holds" ∷ []
factWords (untilHeld A B)   =
  fml (A U B) ∷ txt " carries over while " ∷ fml B ∷ txt " fails" ∷ []
factWords (untilFailed A B) =
  fml (¬ (A U B)) ∷ txt " carries over while " ∷ fml A ∷ txt " holds" ∷ []

-- A fact A ⇒ A: true whatever the next state, so not printed.
trivialFact : Formula -> Bool
trivialFact (var n) = false
trivialFact ⊤       = false
trivialFact ⊥       = false
trivialFact (¬ A)   = false
trivialFact (A ⇒ B) = A ≡ᶠ B
trivialFact (A ∧ B) = false
trivialFact (A ∨ B) = false
trivialFact (○ A)   = false
trivialFact (□ A)   = false
trivialFact (A U B) = false

-- The words at the fact F itself: a fact about ○ B is ○ B ⇒ ○ B where ○ B
-- holds, and says something only where it fails, as ¬ ○ B ⇒ ○ ¬ B.
factWordsAt : FactKind -> Formula -> Note
factWordsAt (aboutNext B) F =
  if trivialFact F then factWords (aboutNext B)
  else (txt "what " ∷ fml (¬ ○ B) ∷ txt " says of the next state" ∷ [])
factWordsAt (boxHeld A)       F = factWords (boxHeld A)
factWordsAt (boxFailed A)     F = factWords (boxFailed A)
factWordsAt (untilHeld A B)   F = factWords (untilHeld A B)
factWordsAt (untilFailed A B) F = factWords (untilFailed A B)

-- The letters of a fact's appendix entry.
factLetters : FactKind -> Letters
factLetters (aboutNext B)     = (B , "A") ∷ []
factLetters (boxHeld A)       = (A , "A") ∷ []
factLetters (boxFailed A)     = (A , "A") ∷ []
factLetters (untilHeld A B)   = (A , "A") ∷ (B , "B") ∷ []
factLetters (untilFailed A B) = (A , "A") ∷ (B , "B") ∷ []

------------------------------------------------------------------------
-- The items of one removal.

module _ (P : Formula) where

  -- The states vs in the order of us, the order of their names χᵢ.
  inOrder : List (Val P) -> List (Val P) -> List (Val P)
  inOrder us vs = filter (λ u -> _∈ᵛ_ P u vs) us

  -- χ₁, χ₂, ... as one note
  statesNote : List (Val P) -> Note
  statesNote []           = []
  statesNote (v ∷ [])     = fml (chi P v) ∷ []
  statesNote (v ∷ w ∷ vs) = fml (chi P v) ∷ txt ", " ∷ statesNote (w ∷ vs)

  private
    -- the first item of a list gets the note, the others none
    noteFirst : Note -> List Item -> List Item
    noteFirst t []                    = []
    noteFirst t (item r _ F d ∷ is) = item r t F d ∷ is

    claims : List (Val P × Σ[ F ∈ Formula ] ⊢ F) -> List Formula
    claims = map (λ q -> fst (snd q))

    -- the premises of a state's step lemma: its facts and the state condition
    factClaims : Val P -> List Formula
    factClaims v =
      filter (λ F -> ¬ᵇ trivialFact F) (map FactNote.fact (factNotes P v)) ++ stateCondition P ∷ []

    stepItem : StepNote P -> Item
    stepItem (stepNote w T d) =
      item (rule stepRule (factClaims w) ((chi P w , "χ") ∷ (T , "T") ∷ []))
           [] _ (mergePC d)

    plainItem : Val P × Σ[ F ∈ Formula ] ⊢ F -> Item
    plainItem (w , F , d) = item plain [] F (mergePC d)

  module _ (us : List (Val P)) (n : RemovalNote P) where
    open RemovalNote n

    private
      D C E : Formula
      D = beta P before
      C = beta P states
      E = beta P (states ++ before)

      first : Bool
      first = null before

      -- the letter D, where there is a hypothesis
      dLetter : Letters
      dLetter = if outright then [] else ((D , "D") ∷ [])

      afterItem : Item
      afterItem =
        if first
          then item plain (txt "removed so far: " ∷ statesNote (inOrder us states)) after (mergePC refutes)
          else item (rule (if outright then joinRule else joinUnderRule)
                          (fst refutation ∷ □ ¬ D ∷ [])
                          ((D , "D") ∷ (C , "C") ∷ (E , "E") ∷ []))
                    (txt "removed so far: " ∷ statesNote (inOrder us (states ++ before))) after
                    (mergePC refutes)

      steps' : List Item
      steps' = map stepItem steps

      stepClaims : List Formula
      stepClaims = map (λ s -> chi P (StepNote.state s) ⇒ ○ StepNote.target s) steps

      sinkItems : List Item
      sinkItems =
        noteFirst (if outright then (txt "it has no successor at all" ∷ [])
                               else (txt "each of its successors was removed" ∷ []))
          steps'
        ++ item (rule (if outright then sinkRule else sinkUnderRule)
                      stepClaims
                      (dLetter ++ map (λ s -> chi P (StepNote.state s) , "χ") steps))
                (txt "a state with no successor cannot start a model" ∷ [])
                (fst refutation) (snd refutation)
        ∷ afterItem ∷ []

      blockItems : List Item
      blockItems =
        noteFirst (if outright then (txt "each state of the block steps only into the block" ∷ [])
                               else (txt "each state of the block steps only into it, or into removed states" ∷ []))
          steps'
        ++ noteFirst (fml holds ∷ txt " holds throughout the block" ∷ []) (map plainItem keeps)
        ++ noteFirst (txt "yet each of its states promises " ∷ fml (¬ □ holds) ∷ thatIsNotAlways holds ∷ [])
                     (map plainItem promised)
        ++ item (rule (if outright then blockRule else blockUnderRule)
                      (stepClaims ++ claims keeps ++ claims promised)
                      (dLetter ++ (C , "C") ∷ (holds , "X") ∷ []))
                (txt "so the block cannot start a model" ∷ [])
                (fst refutation) (snd refutation)
        ∷ afterItem ∷ []

      itemsBy : Why P -> List Item
      itemsBy isSink       = sinkItems
      itemsBy (promises e) = blockItems

    removalItems : List Item
    removalItems = itemsBy why

  private
    removals : List (Val P) -> Nat -> List (RemovalNote P) -> List (Section P)
    removals us k []       = []
    removals us k (n ∷ ns) = section (removalH k n) (removalItems us n) ∷ removals us (suc k) ns

    factItems : FactNote P -> List Item
    factItems (factNote k F d) =
      if trivialFact F then [] else (item (fact k) (factWordsAt k F) F (mergePC d) ∷ [])

  -- The parts, for the states us of Ust and the certificate's removals,
  -- concluding Q by d.
  parts : List (Val P) -> List (RemovalNote P) -> (Q : Formula) -> ⊢ Q -> List (Section P)
  parts us rs Q d =
    section stateConditionH
      (item plain (txt "what every state satisfies" ∷ []) _
            (mergePC (stateConditionDerivable P)) ∷ [])
    ∷ section factsH (concatMap (λ v -> concatMap factItems (factNotes P v)) us)
    ∷ removals us 1 rs
    ++ section conclusionH
         (item plain (txt "no state contains " ∷ fml P ∷ txt ": each was removed" ∷ []) _ d ∷ [])
    ∷ []

-- The outline of the derivation of Q from a certificate for Ust (¬ Q).  The
-- notes and the conclusion come from one fold of the certificate (certTraced),
-- so its derivations are built once.
outline : (Q : Formula) -> Cert (¬ Q) (evPreds (¬ Q)) (Ust (¬ Q)) -> List (Section (¬ Q))
outline Q c = fromTraced (certTraced (¬ Q) c)
  where
    fromTraced : Known (¬ Q) [] × List (RemovalNote (¬ Q)) -> List (Section (¬ Q))
    fromTraced t = parts (¬ Q) (Ust (¬ Q)) (snd t) Q (provableKnown Q (fst t))
