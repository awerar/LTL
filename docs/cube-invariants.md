# Cube invariants: refuting a removal by a smaller invariant

This is a design sketch. Nothing in it is implemented yet.

## The problem

A block removal (`blockOutright`, `blockRef`) uses `beta C` as its invariant.
`beta C` is the disjunction of the characteristic formulas of the block's
states, and each `chi z` mentions every atom of P. So the invariant step
`chi z ⇒ ○ beta C` needs the full step lemma of every state in C. That
lemma uses a transition for every demand of z, including the long ones: a ¬ □ A
transition is 13 lines (appendix A1/A2).

Most of those literals have nothing to do with why the block fails. In
`□ (p ∧ q) ⇒ □ p ∧ □ q` (`gand`, 74 lines today), all three states are
removed for the same reason. `□ (p ∧ q)` is an invariant on its own: it
steps to itself, and it implies p and q. The literals `□ p`, `¬ □ q`, … of
each χᵢ only cost lines, and they drag in A1 and A2.

## The idea

For a block C with its `Missed C` (eventuality, `X`, `eachX`, `each¬□`), we
look for a **cube**: the literals of a representative state v over a list
Ks of atoms,

    cube v Ks = ⋀ (map (litOf v) Ks)

such that

1. the cube is an invariant of the whole state graph: `⊢ cube ⇒ ○ cube`;
2. the cube forces X: `⊢ cube ⇒ X`;
3. every state of C lies in the cube: `⊢ chi z ⇒ cube` for z ∈ C.

Then C is refuted outright, by the same proof as `blockOutright`, with the
cube in place of `beta C`:

    refute (⇒Trans (betaElimPC C toCube)
                   (⇒Trans (indRule cubeStep) (□Mono cubeX)))
           (betaElimPC C each¬□)

`cube ⇒ □ cube` by (Ind), so `cube ⇒ □ X` by `□Mono`. Every z ∈ C implies
the cube, so it implies `□ X`, while `each¬□` says it implies `¬ □ X`.

This is IC3-style cube generalisation, applied to the eventuality
argument. No hypothesis `□ ¬ beta done` is needed: condition 1 is checked
over all of `allStates`, not only the states still in the graph. So the
result goes to `removeOutright` whatever has been removed before.

## The three conditions as Boolean checks

Each condition is a Boolean test over `allStates`, decided by computation
(`≡ true` by `refl`), and read back as a `Tautology` in `Taut`'s style.
Under a reading ρ that meets the state condition, `skelRow ρ` is a state
(`skelRow∈allStates`), and `reads`/`litReads` say it agrees with ρ on
`sub P`. So a fact about every state is a fact about every ρ.

- **The cube's demands.** `cubeDemands v Ks` are the demands of v whose
  transition premises lie in the cube. These premises are `○ B` for a next
  demand, `boxPremises v A`, and `untilPremises v (A , B)`. `cubeTransitions v Ks`
  are the matching members of `transitions v`.
- **Check 1, closure.** Every state meeting `cubeDemands v Ks` agrees with
  v on Ks. This gives
  `Tautology (stateCondition ⇒ ⇒List (cubeDemands v Ks) (cube v Ks))`. It
  plays the part `tautStep` plays for `chi v`, with the cube where
  `beta (outs allStates v)` was.
- **Check 2, X is forced.** Every state agreeing with v on Ks makes X
  true. This gives `Tautology (stateCondition ⇒ cube v Ks ⇒ X)`. For
  ¬ □ A, X is A. For A U B, X is ¬ B, the X that `missed` builds.
- **Check 3, C is inside.** `all (λ z -> agrees z v Ks) C`, where
  `agrees z v Ks = all (λ Y -> holdsIn z Y ⇔ᵇ holdsIn v Y) Ks`. This
  gives `chi z ⇒ cube v Ks` for z ∈ C, a projection like `tautProj`.

## The cube's step lemma

`⊢ cube ⇒ ○ cube` is built like `stepLemma`:

- one pc node like `tautTransitions`, its premises the cube's transitions;
- the (K○) instances `kSteps (cubeDemands v Ks) cube`;
- `○ (⇒List (cubeDemands v Ks) cube)`, by `gen` and (Exp) from check 1
  and `stateConditionDerivable`.

Done cleanly, `stepLemma` and the cube lemma become two instances of one
lemma about a source conjunction of v's literals. The parameters are the
literals, the demands they cover, and their transitions, all bound once by
`shareEq`. `chi v` is that conjunction over all of `atoms P`. It equals
the full cube only up to `reads`, not by computation, so the generalised
lemma takes the literal list as an argument.

## Finding the cube

The search is untrusted and its result is checked again, so it can be
greedy and simple:

1. Start from Ks₀, the members of `sub P` on which all of C agrees. Check 3 holds by
   construction.
2. Try to drop one literal at a time, keeping a drop when checks 1 and 2
   still hold.
   - Check 2 gets harder as Ks shrinks.
   - Check 1 is not monotone: fewer literals mean fewer demands but fewer
     things to agree on.
3. Drop the costly literals first. Compound literals (¬, ⇒, ∧, ∨) go
   first, or they pin the literals they depend on. Then come pending
   ¬ □ A and A U B literals, whose transitions are the long ones. Then ○
   literals, then variables, and □ A literals last. Two passes find the
   cubes of the experiment below.
4. If even Ks₀ fails check 1, fall back to the `beta C` proof as it is
   today. This can happen for a multi-state block whose common demands are
   met by states outside C.

At the call site this is a `with` on the combined check, like
`bySuccessors (selfContained C) refl`. The true branch gives the cube
refutation. The false branch gives `blockOutright` or `blockRef`
unchanged. Termination and the certificate are untouched: the cube only
changes how a removal is refuted, not which removals happen.

**Sinks.** A sink is the same with X dropped. A cube whose demands no
state meets gives `Tautology (stateCondition ⇒ ⇒List D ⊥)`, so
`cube ⇒ ○ ⊥`, and `¬○⊥` refutes it, as `sinkOutright` does today with
`chi x`.

## Worked example: `gand`

There is one cube, `□ (p ∧ q)`:

- **Check 1.** Its only demand is `□ (p ∧ q)` next, and any state with
  that literal agrees with it.
- **Check 2.** The state condition gives `□ (p ∧ q) ⇒ p ∧ q`. So it
  forces p (removals 2 and 3) and q (removal 1).
- **Check 3.** All three states contain `□ (p ∧ q)`.

The proof becomes roughly:

| Part | Lines |
|---|---|
| The state condition | 7 |
| One transition (`□ (p ∧ q) ⇒ ○ □ (p ∧ q)`) | 1 |
| The cube's step lemma and `cube ⇒ □ cube` | ~4 |
| `cube ⇒ □ p` and `cube ⇒ □ q` (pc, gen, K□, pc each) | 8 |
| One line `¬ χᵢ` per removal, plus the joins | ~5 |
| Conclusion | 1 |

That is about 25–30 lines, against 74. There are no per-state step lemmas
and no appendix, because no ¬ □ literal is in the cube.

This is a hand estimate. The other formulas need measuring. `axK3`/`axK4`
and `axG` have several blocks per certificate; whether their blocks pass
check 1 at a small Ks, or fall back, is the main unknown.

## Printing

`Outline` gets an "Invariants" section before the removals. For each
distinct cube it holds the cube's step lemma, `cube ⇒ □ cube`, and
`cube ⇒ □ X` for each X used. `Pretty` names the cubes I₁, I₂, …, as it
names χᵢ and βⱼ (`Named`). A removal refuted by a cube then reads as
`χᵢ ⇒ I₁`, `I₁ ⇒ □ p`, `χᵢ ⇒ ¬ □ p`, `¬ χᵢ`, and its sketch line names the
invariant.

The derivation is a tree. A cube shared by several removals is derived
once per use there, and printed once, because `keptLines` dedups by
formula.

## Files

- **New P-module, `LTL/7-SCC/Cube.agda`** (or `5-States/`): `cube`,
  `cubeDemands`, `cubeTransitions`, the three checks, the search, and
  `cubeRefutes`.
- **`Taut`**: the Boolean-to-`Tautology` bridges for checks 1–3, next to
  `tautStep`/`tautProj`.
- **`StepLemma`**: the step lemma generalised to a source conjunction.
- **`SccExtract`**: `firstBlock`, `blockStep`, `firstSink`, `sinkStep` try
  a cube first. `certTrace`'s `RemovalNote` records the cube used.
- **`Outline`, `Pretty`**: the Invariants section and the Iₖ names.
- **`Checks`**: refl checks for the search, e.g. that `gand`'s cube is
  `□ (p ∧ q) ∷ []`, and the expected strings that change.
- **Docs**: CLAUDE.md, `proof-shape.tex` and `certificate-to-proof.tex`
  gain the cube refutation as a third way a block goes.

## Costs and risks

- **Runtime.** The checks run over `allStates` once per attempted drop:
  about |atoms P| × |allStates| × |Ks| evaluations per removal. This is
  comparable to `selfContained` and the step lemmas it may replace, but
  the slow formulas (`axK5`, the Examples module) need timing.
- **Proof size in the tree.** A shared cube is rebuilt per removal in the
  term, though printed once. If that hurts, `Removed` could carry the
  cubes proved so far.
- **Review.** `SccExtract`, `StepLemma` and `Taut` change, so their
  review marks go stale.

## Experiment: does a cube exist?

A Boolean-only version of the search (the three checks, the greedy
search, and the relative form of check 1; no derivations) was run on every
removal of the certificates in the test batch. The script stayed outside
the repository.

**Literals over atoms only: most removals fall back.** The transitions of a
pending ¬ □ A need the literal A, and the transitions of A U B need A or B. These
are usually not atoms (in `gand2`, ¬ □ (p ∧ q) needs p ∧ q), so their
demands can never be in the cube. With atoms only, `gand2`, `for`, `axG`,
`ax4M`, `lin1`, `axG0`, `axK3`, `axK4`, `uweak` and `uor` fall back on
every block.

**Literals over `sub P`: every removal gets a cube.** Compound literals
are dropped first, and the greedy pass is run twice:

| Formula | Removals | Cubes (literals; * = relative) |
|---|---|---|
| `gand` | 3 | `□ (p ∧ q)` for all three |
| `gand2` | 1 | `□ p ∧ □ q` |
| `for` | 1 | `□ ¬ p ∧ □ ¬ q` |
| `kbox` | 1 | `□ (p ⇒ q) ∧ □ p` |
| `ind` | 1 | 3 |
| `ax4M` | 1 | 2 |
| `lin1` | 1 | 6 (2 pending) |
| `uweak`, `umono`, `uor` | 1 each | 3, 5, 5 |
| `axG` | 3 | 1, 1, 4* |
| `axG0` | 5 | 1, 1, 1*, 2*, 4* |
| `axK3`, `axK4` | 2 each | 1, 4* |
| `axK5` | 14 | 1–3 outright (×6), 2–5* (×8) |
| `xand`, `xnot`, `gx` (sinks) | 16, 4, 1 | 2–3 each |

- **Single-state blocks.** Every one gets an outright cube, nearly always
  of 1–3 literals with no pending literal. Those need neither per-state
  step lemmas nor the long ¬ □ transitions.
- **Multi-state blocks.** None gets an outright cube; every one gets a
  relative cube. These have 1–5 literals and often contain the pending
  eventuality, so they keep its long transition.
- **Search cost.** Negligible: every formula, `axK5` included (59
  states), runs in a few seconds, including Agda's load.

So open question 1 is settled: literals over `sub P`. Open question 2 is
settled too: relative cubes are needed for every multi-state block.

## Open questions

1. **Literal domain.** Settled by the experiment: `sub P`. A literal on
   a compound formula is still read off `chi z` by one pc node.
2. **Relative cubes.** Settled: needed. A block whose cube steps outside
   itself, but only into removed states, is refuted under the hypothesis
   `□ ¬ beta done`, with check 1 reading "agrees with v on Ks, or lies in
   `done`", feeding `removeBy`.
3. **Early removal.** A cube refutes every state in it that promises
   ¬ □ X, not only C. Should those states join `done` early, or should the
   certificate stay as `fairOrCert` built it? Keeping the certificate is
   simpler.
4. **Benchmarks.** May the `9-Benchmarks` modules be typechecked to time
   the change?
