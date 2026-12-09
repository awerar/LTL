# Examples

What `tools/show-proof` prints for a few formulas. Each block below is the
tool's output, unedited; run the command above it to reproduce it (a run
takes a second or two once the modules are checked). The mathematics behind
the output is in [deciding-ltl.pdf](deciding-ltl.pdf): the sketch at the top
of a proof is the argument of its Section 8, and the derivation below it is
that argument written out in the proof system.

Formulas can be typed in ASCII (`G` always, `F` eventually, `X` next, `U`
until, `->`, `&`, `|`, `~`) or in Agda syntax; see the
[README](../README.md#viewing-proofs) for the full syntax and the options.

## A valid formula, proved by one axiom

```sh
tools/show-proof 'p U q -> F q'
```

```
⊢ p U q ⇒ ◇ q

Size: 1 line.

It is an instance of the axiom UEv, so its proof is that line.

1  UEv  p U q ⇒ ◇ q
```

The formula is an instance of the axiom (UEv), and the printed proof is that
one line.

## A valid formula, proved by refuting a block

```sh
tools/show-proof 'G p -> G G p'
```

The negation has one state, χ₁, which steps only to itself. In it `□ p`
holds, and so holds for ever, yet the state promises that `□ p` fails at
some point. Induction (Ind) turns "χ₁ steps only into χ₁" into "χ₁ holds for
ever", which contradicts the promise. The appendix derives the three rules
the proof uses once each, with letters for the formulas that change.

```
⊢ □ p ⇒ □ □ p

Size: 11 lines in the proof, and 29 lines in the appendix deriving its 3 rules (40 in all).

Suppose some model satisfies ¬ (□ p ⇒ □ □ p).  Its first instant
satisfies a state containing it, and each later instant a successor of
the state before; so every instant satisfies this state:

  χ₁, which contains □ p, p, ¬ □ □ p

Where each state can go at the next instant (its successors):
  χ₁   →  χ₁

None of them can start a model.  In the order the proof removes them:
  1. χ₁ steps only to itself, and □ p holds in it; yet it promises ¬ □ □ p, which needs ¬ □ p at some point

So no model satisfies ¬ (□ p ⇒ □ □ p), and □ p ⇒ □ □ p is valid.
The derivation below proves each step; χᵢ names the state of row i.

The state condition: what every state satisfies
 1  Exp             □ p ⇒ p ∧ ○ p ∧ ○ □ p
 2  PC 1            □ p ⇒ p
 3  PC Exp          □ □ p ⇒ □ p
 4  PC 2, 3         (□ p ⇒ p) ∧ (□ □ p ⇒ □ p)    -- what every state satisfies

Transitions: what each state demands of the next
 5  PC 1            □ p ⇒ ○ □ p    -- □ p carries over to the next state
 6  [keep ¬□]       ¬ □ □ p ⇒ □ p ⇒ ○ ¬ □ □ p    -- ¬ □ □ p carries over while □ p holds

Removal 1: χ₁, a block where □ p always holds
 7  [step] 5, 6, 4  χ₁ ⇒ ○ χ₁    -- each state of the block steps only into the block
 8  PC              χ₁ ⇒ □ p    -- □ p holds throughout the block
 9  PC              χ₁ ⇒ ¬ □ □ p    -- yet each of its states promises ¬ □ □ p
10  [block] 7–9     ¬ χ₁    -- so the block cannot start a model

Conclusion
11  PC 4, 10        □ p ⇒ □ □ p    -- no state contains ¬ (□ p ⇒ □ □ p): each was removed

Appendix: derived rules
The proof above applies a few derived rules over and over: that a promise
carries over to the next state, the step from a state's transitions to
where it can go next, the refutation of a sink or a block, and the joining
of a removal to those before it.  Each is derived here once, at one of its
uses, with letters for the formulas that change from use to use; every other
use is the same derivation with other formulas.  The lines marked premise
are what the rule is applied to, proved where the rule is used.

Rule [keep ¬□]:  ¬ □ A carries over while A holds
Shown at its use in line 6, where A is □ p:
 1  PC Exp     □ A ⇒ A ∧ ○ □ A
 2  Gen 1      □ (□ A ⇒ A ∧ ○ □ A)
 3  PC Exp, 2  ○ (□ A ⇒ A ∧ ○ □ A)
 4  MP K○, 3   ○ □ A ⇒ ○ (A ∧ ○ □ A)
 5  PC 4       A ∧ ○ □ A ⇒ ○ (A ∧ ○ □ A)
 6  Gen 5      □ (A ∧ ○ □ A ⇒ ○ (A ∧ ○ □ A))
 7  MP Ind, 6  A ∧ ○ □ A ⇒ □ (A ∧ ○ □ A)
 8  PC         A ∧ ○ □ A ⇒ A
 9  Gen 8      □ (A ∧ ○ □ A ⇒ A)
10  MP K□, 9   □ (A ∧ ○ □ A) ⇒ □ A
11  PC 7, 10   A ∧ ○ □ A ⇒ □ A
12  PC Lin     ¬ ○ □ A ⇒ ○ ¬ □ A
13  PC 11, 12  ¬ □ A ⇒ A ⇒ ○ ¬ □ A

Rule [step]:  from the transitions of a state χ (what it demands of the next state) and the state condition, χ ⇒ ○ T, for any T that the disjunction of χ's successors implies
Shown at its use in line 7, where χ is χ₁, T is χ₁:
1  premise            □ p ⇒ ○ □ p
2  premise            ¬ □ □ p ⇒ □ p ⇒ ○ ¬ □ □ p
3  premise            (□ p ⇒ p) ∧ (□ □ p ⇒ □ p)
4  PC 3               □ p ⇒ ¬ □ □ p ⇒ χ
5  Gen 4              □ (□ p ⇒ ¬ □ □ p ⇒ χ)
6  PC Exp, 5          ○ (□ p ⇒ ¬ □ □ p ⇒ χ)
7  PC 1, 2, K○ ×2, 6  χ ⇒ ○ χ

Rule [block]:  if every state of C steps into C, and each implies X and ¬ □ X, infer ¬ C: by (Ind), C ⇒ □ C, so C ⇒ □ X
Shown at its use in line 10, where C is χ₁, X is □ p:
1  premise    C ⇒ ○ C
2  premise    C ⇒ X
3  premise    C ⇒ ¬ □ X
4  Gen 1      □ (C ⇒ ○ C)
5  MP Ind, 4  C ⇒ □ C
6  Gen 2      □ (C ⇒ X)
7  MP K□, 6   □ C ⇒ □ X
8  PC 5, 7    C ⇒ □ X
9  PC 8, 3    ¬ C
```

## A larger proof: the sketch

```sh
tools/show-proof 'F G p -> G F p'
```

Four states, removed in three steps. The full output (95 lines) follows the
same layout as above; here is its opening sketch:

```
⊢ ◇ □ p ⇒ □ ◇ p

Size: 33 lines in the proof, and 62 lines in the appendix deriving its 6 rules (95 in all).

Suppose some model satisfies ¬ (◇ □ p ⇒ □ ◇ p).  Its first instant
satisfies a state containing it, and each later instant a successor of
the state before; so every instant satisfies one of these states:

         □ p   p   □ ¬ p
  χ₁     ✓     ✓   ✗    
  χ₂     ✗     ✓   ✗    
  χ₃     ✗     ✗   ✓    
  χ₄     ✗     ✗   ✗    
  and every state also contains ◇ □ p, ◇ □ ¬ p

Where each state can go at the next instant (its successors):
  χ₁   →  χ₁
  χ₂   →  χ₂, χ₃, χ₄
  χ₃   →  χ₃
  χ₄   →  χ₁, χ₂, χ₄

None of them can start a model.  In the order the proof removes them:
  1. χ₁ steps only to itself, and ◇ p holds in it; yet it promises ◇ □ ¬ p, which needs □ ¬ p at some point
  2. χ₃ steps only to itself, and ¬ □ p holds in it; yet it promises ◇ □ p, which needs □ p at some point
  3. χ₂, χ₄ step only among themselves (or to removed states), and ¬ □ p holds in each; yet they promise ◇ □ p, which needs □ p at some point

So no model satisfies ¬ (◇ □ p ⇒ □ ◇ p), and ◇ □ p ⇒ □ ◇ p is valid.
The derivation below proves each step; χᵢ names the state of row i.
```

## An invalid formula: a lasso countermodel

```sh
tools/show-proof 'F p & F q -> F (p & q)'
```

The procedure finds a cycle in the state graph of the negation that keeps
every promise, and reads it as a lasso: `p` at time 0, `q` at time 1, then
nothing, for ever. The formula is false at time 0 of it.

```
⊬ ◇ p ∧ ◇ q ⇒ ◇ (p ∧ q)

Countermodel: the formula is false at time 0.  Variables true at each time:
    0  {p}
    1  {q}
    2  {}
then repeating forever:
    3  {}
  (back to time 3)
```

## More

```sh
tools/show-proof --flat 'G p -> G G p'                 # the derivation as one list
tools/show-proof --html proof.html 'F G p -> G F p'    # a page whose parts fold
tools/show-proof --tree 6 'G p -> p'                   # a proof tree, to depth 6
```

`LTL/9-Benchmarks/KnownVerdicts.agda` decides the 46 formulas of Figure 11
of Schmitt and Goubault-Larrecq inside Agda, and
`LTL/9-Benchmarks/WorkedExample.agda` works through `F a & F b -> F (a & b)`
as a course's lecture notes do by hand. The formulas have names in
`LTL/9-Tests/Formulas.agda`, which `show-proof` accepts:
`tools/show-proof axG`, `tools/show-proof uConv`.
