{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.9-Display.Outline -- a derivation of Q, cut into the parts a
-- reader follows: the state condition, the transitions, one part per
-- removal of the certificate (its step lemmas, aimed where the removal needs
-- them, and its refutation), and the conclusion.  Each part lists the
-- derivations it proves, with a note in words on what each is.  A
-- derivation that applies one of the proof's recurring derived rules (Rule)
-- is listed with that rule and its premises, so LTL.9-Display.Pretty can
-- print it as one line and derive the rule once, in an appendix.
--
-- Off the proof path: nothing here is used by decideCorrect.  The pieces
-- are the very derivations decide Q is built from (the same certificate,
-- step lemmas and transitions), merged as decide Q is (mergePC), so the
-- conclusion's lines cite them.  A refutation, which the print derives
-- only in the appendix, is left unmerged there, so it cites the premises
-- its rule names.

module LTL.9-Display.Outline where

open import LTL.8-Procedures.Everything
open import LTL.9-Display.Trace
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
  stepRule                 : Rule   -- χ ⇒ ○ T from χ's transitions
  sinkRule sinkUnderRule   : Rule   -- ¬ χ, □ ¬ D ⇒ ¬ χ
  blockRule blockUnderRule : Rule   -- ¬ C, □ ¬ D ⇒ ¬ C
  joinRule joinUnderRule   : Rule   -- □ ¬ E, from ¬ C, resp. □ ¬ D ⇒ ¬ C, and □ ¬ D

-- What a transition is about: the next-step formula ○ B, or □ A,
-- resp. A U B, which the state makes true or false.
data TransitionKind : Set where
  aboutNext             : Formula -> TransitionKind               -- ○ B
  boxHeld boxFailed     : Formula -> TransitionKind               -- □ A
  untilHeld untilFailed : Formula -> Formula -> TransitionKind    -- A U B

-- What a derivation in an outline is.
data Role : Set where
  plain      : Role
  transition : TransitionKind -> Role                    -- a transition
  rule       : Rule -> List Formula -> Letters -> Role   -- with its premises

record Item : Set where
  constructor item
  field
    role    : Role
    note    : Note
    formula : Formula
    proof   : ⊢ formula

data Heading (P : Formula) : Set where
  stateConditionH transitionsH conclusionH : Heading P
  removalH : Nat -> RemovalNote P -> Heading P

record Section (P : Formula) : Set where
  constructor section
  field
    heading : Heading P
    items   : List Item

------------------------------------------------------------------------
-- Transitions.

-- A transition as printing describes it: what it is about, the formula,
-- and its derivation.
data TransitionNote : Set where
  transitionNote : TransitionKind -> (F : Formula) -> ⊢ F -> TransitionNote

-- What a transition says, in words.
transitionWords : TransitionKind -> Note
transitionWords (aboutNext B)     = txt "what " ∷ fml (○ B) ∷ txt " says of the next state" ∷ []
transitionWords (boxHeld A)       = fml (□ A) ∷ txt " carries over to the next state" ∷ []
transitionWords (boxFailed A)     =
  fml (¬ □ A) ∷ txt " carries over while " ∷ fml A ∷ txt " holds" ∷ []
transitionWords (untilHeld A B)   =
  fml (A U B) ∷ txt " carries over while " ∷ fml B ∷ txt " fails" ∷ []
transitionWords (untilFailed A B) =
  fml (¬ (A U B)) ∷ txt " carries over while " ∷ fml A ∷ txt " holds" ∷ []

-- A transition A ⇒ A: true whatever the next state, so not printed.
trivialTransition : Formula -> Bool
trivialTransition (var n) = false
trivialTransition ⊤       = false
trivialTransition ⊥       = false
trivialTransition (¬ A)   = false
trivialTransition (A ⇒ B) = A ≡ᶠ B
trivialTransition (A ⇔ B) = false
trivialTransition (A ∧ B) = false
trivialTransition (A ∨ B) = false
trivialTransition (○ A)   = false
trivialTransition (□ A)   = false
trivialTransition (A U B) = false

-- The words at the transition F itself: a transition about ○ B is ○ B ⇒ ○ B
-- where ○ B holds, and says something only where it fails, as ¬ ○ B ⇒ ○ ¬ B.
transitionWordsAt : TransitionKind -> Formula -> Note
transitionWordsAt (aboutNext B) F =
  if trivialTransition F then transitionWords (aboutNext B)
  else (txt "what " ∷ fml (¬ ○ B) ∷ txt " says of the next state" ∷ [])
transitionWordsAt (boxHeld A)       F = transitionWords (boxHeld A)
transitionWordsAt (boxFailed A)     F = transitionWords (boxFailed A)
transitionWordsAt (untilHeld A B)   F = transitionWords (untilHeld A B)
transitionWordsAt (untilFailed A B) F = transitionWords (untilFailed A B)

-- The letters of a transition's appendix entry.
transitionLetters : TransitionKind -> Letters
transitionLetters (aboutNext B)     = (B , "A") ∷ []
transitionLetters (boxHeld A)       = (A , "A") ∷ []
transitionLetters (boxFailed A)     = (A , "A") ∷ []
transitionLetters (untilHeld A B)   = (A , "A") ∷ (B , "B") ∷ []
transitionLetters (untilFailed A B) = (A , "A") ∷ (B , "B") ∷ []

------------------------------------------------------------------------
-- The items of one removal.

module _ (P : Formula) where

  -- The transitions of v (LTL.5-States.Step's transitions, in order), each
  -- with what it is about.
  transitionNotes : Val P -> List TransitionNote
  transitionNotes v =
    mapIn (nexts P) (λ B m -> transitionNote (aboutNext B) _ (nextTransitionDerivable P v B m))
    ++ mapIn (demandedBoxes P v)
         (λ A m -> transitionNote ((if holdsIn P v (□ A) then boxHeld else boxFailed) A)
                                  _ (boxTransitionDerivable P v A m))
    ++ mapIn (demandedUntils P v)
         (λ { (A , B) m ->
                transitionNote ((if holdsIn P v (A U B) then untilHeld else untilFailed) A B)
                               _ (untilTransitionDerivable P v (A , B) m) })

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

    -- the premises of a state's step lemma: its transitions and the state condition
    transitionClaims : Val P -> List Formula
    transitionClaims v =
      filter (λ F -> ¬ᵇ trivialTransition F) (transitions P v) ++ stateCondition P ∷ []

    stepItem : StepNote P -> Item
    stepItem (stepNote w T d) =
      item (rule stepRule (transitionClaims w) ((chi P w , "χ") ∷ (T , "T") ∷ []))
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

    transitionItems : TransitionNote -> List Item
    transitionItems (transitionNote k F d) =
      if trivialTransition F then [] else (item (transition k) (transitionWordsAt k F) F (mergePC d) ∷ [])

  -- The parts, for the states us of Ust and the certificate's removals,
  -- concluding Q by d.
  parts : List (Val P) -> List (RemovalNote P) -> (Q : Formula) -> ⊢ Q -> List (Section P)
  parts us rs Q d =
    section stateConditionH
      (item plain (txt "what every state satisfies" ∷ []) _
            (mergePC (stateConditionDerivable P)) ∷ [])
    ∷ section transitionsH (concatMap (λ v -> concatMap transitionItems (transitionNotes v)) us)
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
