# CLAUDE.md

Constructive LTL decision procedures in Agda. Given `Q : Formula`, the
procedures return `⊢ Q ⊎ Countermodel Q`: a Hilbert-style
derivation or a certified finite lasso countermodel.

## Ground rules

- `LTL/Statement.agda` is the user's hand-checked specification (LTL
  semantics, `Valid`, the proof system `⊢`, `LassoCountermodel`,
  `DecisionProcedure`, and the record `Statement` of obligations). **Never edit
  it**; if it needs a change, tell the user. `Formula` with its constructors
  (re-exported by `LTL/2-Syntax/Formula.agda`), `⊢` (by `Deriv`),
  `not`/`imp`/`eq`/`and`/`or` (as `¬ᵇ`/`⇒ᵇ`/`⇔ᵇ`/`∧ᵇ`/`∨ᵇ`, by `Prelude`), `⊎`, `Σ`,
  `×` (by `Prelude`) and `Empty`/`Unit` (by `Base`) are its own, with the
  same fixities, and
  `Bool`/`List` are Agda's builtins, so its `Instant`/`Period` use our types.
  Import it qualified (`import LTL.Statement as S`) because its other names clash.
- `LTL/Main.agda` is hand-checked the same way: the few lines stating that
  `Statement`'s obligations hold (`statement : S.Statement`). **Never edit it**
  either; if a rename elsewhere breaks it, tell the user. Both files are
  untracked by `tools/proof-map`, and a local hook blocks edits to them.
- Agda 2.8.0, **no standard library**. Every file starts with
  `{-# OPTIONS --safe --without-K --exact-split #-}`. Keep it that way: no
  postulates, holes, or termination pragmas. Agda's own `Agda.Builtin.*`
  modules are fine (`Base` re-exports `Agda.Builtin.Nat`).
- Typecheck with e.g. `agda LTL/Main.agda`; `LTL.agda-lib` at the root
  supplies the include path, and interfaces go to `_build/` (see README for
  the full list). The modules in `LTL/Benchmarks/`
  (`KnownVerdicts`, `WorkedExample`) are slow; the core proof
  modules should stay fast.
- Language: `var n`, `⊤`, `⊥`, `¬ A`, `A ⇒ B`, `A ⇔ B`, `A ∧ B`, `A ∨ B`,
  `○ A` (next), `□ A` (always), `A U B` (until, `infixr 25`). `◇ A` is an
  abbreviation
  (`LTL/2-Syntax/Formula.agda`, with `⋀`/`⋁` over lists). Implication is `⇒` because Agda
  reserves `→`. Lemma names use the same symbols (`⇒Trans`, `□Elim`, `k□`,
  `uPersist`).
- Prelude notation follows Agda's standard library: `x ≡ y` (`sym`, `trans`,
  `cong`, `subst`), `A ⊎ B` (`inl`/`inr`; case analysis `[ f , g ] x`, with
  lambda branches parenthesised), `Σ[ x ∈ A ] B` and `A × B` (both built with
  `_,_`; `fst`/`snd`; `Statement`'s `σ , n ⊨ A` parses beside it), `x ∷ xs`,
  `xs ++ ys`, `x ∈ xs` (`here`/`there`), `xs ⊆ ys`, `m + n`, `m ∸ n`,
  `if b then x else y` (a branch with an infix operator parenthesised,
  `if p x then (x ∷ xs) else xs`), and list helpers `filter any all null concatMap`
  (and `mapIn`, a map with each member's membership at hand).
  Quantifiers bounded by a list: `∀[ x ∈ xs ] B` for `(x : _) -> x ∈ xs -> B`,
  `∀ⁱ[ x ∈ xs ] B` for `{x : _} -> x ∈ xs -> B` (x read off the membership
  proof; callers pass only `m`), and `∃[ x ∈ xs ] B` for
  `Σ[ x ∈ _ ] x ∈ xs × B` (the witness is a pair field, so it has no implicit
  variant). Bounded by a set: `∀[ x ∈ˢ E ] B` for
  `(x : _) -> x ∈ˢ E -> B` (no implicit form: `x ∈ˢ E` does not determine
  x). The notation's body stops at the first unparenthesised `->` (and a `⊎`
  body needs parentheses). Use them consistently: a written binder followed
  at once by its membership and then one conclusion is always the notation
  (an inclusion is `xs ⊆ ys`, `E ⊆ˢ F` or `Inside xs Pool`); inside a
  hypothesis or an abbreviation the body may be one parenthesised implication,
  `∀[ x ∈ C ] (H -> B)` (as in `Closed`, `circuitFair`); a definition's own
  telescope with more premises stays written out. Elements that are private
  variables have no binder to replace.
- Sets and tests are different types (`LTL/1-Lib/Subsets.agda`). A **test**
  is `A -> Bool`, computed with at a point: the argument of
  `filter`/`any`/`all`/`decideAll`/`decideAny`, combined with `∧ᵇ ∨ᵇ ¬ᵇ`, or
  a definition's Boolean body (`G`, `step`, `holdsIn`, `evalAt`, `isState`,
  `wanted`, `missing`, `∈ᵛ`); facts about it read `p x ≡ true`. A **set** is
  `Subset A`, a record wrapping a test so that it cannot be applied: what a
  statement ranges over or combines as a whole (pools, `Apart x`, `Seeds`,
  the fairness sets `fs`/`evPred e`, `States`), asked only `x ∈ˢ E` /
  `x ∉ˢ E`. They meet explicitly: `⟦ p ⟧` is the set a test carves out,
  `test E` the test deciding membership (to pass a set to `any`). By eta
  `x ∈ˢ ⟦ p ⟧` is `p x ≡ true`, so proofs convert for free; where a proof
  uses a membership as a test result in a way the reader should see, it goes
  through a named bridge (`inStates-at`). "Set" means `Subset` only: lists
  (`Subgraph`, components, accumulators) are lists, with `∈`, `∈ᵛ`, `⊆`,
  `∖`, and a list's set is `listSet xs`. A list inside a set is always
  `Inside xs E`, never written out. `evPred` keeps its name although it is a
  set.
  Boolean-valued operators carry a superscript naming their domain:
  connectives `∧ᵇ ∨ᵇ ¬ᵇ ⇒ᵇ ⇔ᵇ` on Bool (the plain symbols are the LTL
  connectives); tests `n ≡ⁿ m`, `n ≤ⁿ m` (`Pretty`'s), `n <ⁿ m` (the builtin `<` that
  `Statement`'s Until clause uses) on Nat, `v ≡ᵛ w`, `v ≢ᵛ w`,
  `v ∈ᵛ us` on nodes (`LTL/1-Lib/DecEq.agda`, re-exported by `Nodes`; valuations
  at the instance `valEq` made in `LTL/5-States/Valuation.agda`), `A ≡ᶠ B` on formulas (all `infix 4.5`,
  so `v ∈ᵛ us ≡ true` needs no parentheses). Lemmas about a symbol use the
  stdlib hyphen style (`∈ᵛ-sound`, `≡ᶠ-refl`); never `foo_bar`, which Agda
  reads as a mixfix operator. The Boolean lemmas, all in the "Boolean lemmas"
  section of `LTL/1-Lib/Prelude.agda`, follow one scheme: `∧ᵇ-trueˡ`, `∧ᵇ-split`,
  `∨ᵇ-introʳ`, `¬ᵇ-true`, `⇒ᵇ-mp`, `⇔ᵇ-sound`; add new ones there. `⊢ A` (`Statement`'s `data ⊢_`,
  re-exported by `LTL/2-Syntax/Deriv.agda`) is derivability. `Empty`/`Unit` keep their names, because
  `⊥`/`⊤` are formulas; both are `Statement`'s, re-exported by `Base`.
  Function types and lambdas stay ASCII (`->`) apart from `λ`.
- Signatures: use the named hypotheses instead of spelling them out:
  `Edges` (`Node -> Node -> Bool`), `Subgraph`
  (`List Node`: a vertex list, read as the subgraph of the edge test it
  induces; the type of every argument a graph notion is taken inside, such
  as `ws` in `outs ws x`, `Reaches ws`, `Cert fs ws`, `Removed ws`, and of
  `Ust`, while visited lists, components and accumulators stay `List Node`),
  `xs ⊆ ys`, `Closed[ G ▷ ws ] C`, `None f C`, `HoldsOutside R ws`,
  `Inside xs Pool`, `Finiteᵛ Pool` (all `LTL/1-Lib/Nodes.agda`; list
  difference `ws ∖ C`, `listSet xs` and `singleton v` are `Membership`'s, in
  `LTL/1-Lib/DecEq.agda`, and a growing search's invariant is
  `Inside (ws ∖ acc) Pool`), `Lasso P v0` (`LTL/6-Countermodel/Lasso.agda`).
  The set algebra is `Subsets`': `E ∩ F`, `E ∪ F`, `E ⊆ˢ F`, with membership
  lemmas `∈-∩⁺`, `∈-∩⁻`, `∈-∪⁻`; a pool shrunk by a pick is `Pool ∩ ⟦ x ≢ᵛ_ ⟧`. The searches recurse on
  `Exhaustible Apart Pool` (`Finiteᵛ Pool` at nodes): `Pool` is the set
  still to pick from, `Apart x` what may follow a pick of x.
  A run of lemmas that share leading arguments, passed on
  unchanged, sits in a `module _ (ws : Subgraph) (G : Edges) where` block, so
  callers outside see the same arguments. When callers apply the whole run
  to one fixed set of arguments, the block is a named module, not opened,
  and each caller applies it once: `ClosureOf` (`module UstSearch = ClosureOf
  withP allStates …`, then `UstSearch.closure`), `ValidAlong`
  (`open ValidAlong lp`). Argument order is the same in every sibling:
  the fairness sets come before the subgraph (`Cert fs ws`, `FairIn fs ws`,
  `Circuit fs ws r`, `FairLoop fs vs v`), and a lemma about one step takes its
  two states, the formula and its membership, then the step
  (`nextKept v w B m st`, `carry v w A mA st`). A start or base point fixed by
  another argument's type is implicit (`eval l A i` for `l : Lasso v0`).
- Implicit arguments: a leading implicit that no clause or `where` block
  names is a `private variable`, declared at the top of the module
  (`A B C : Set` and `x y : A` in `Base`/`Prelude`/`ListTests`/`Subsets`/`Exhaustible`, the formulas
  `A B C D : Formula` in `Prop`/`Temporal`, trail endpoints,
  visited lists, `ws` and the search's pool `Pool` in `Graph`/`FairGraph`), so
  `⇒Trans : ⊢ A ⇒ B -> ⊢ B ⇒ C -> ⊢ A ⇒ C`. A variable is not in scope in the
  body: a definition whose clauses bind its implicits (`∧Fst {A} {B} = …`)
  keeps its binders, and one whose body needs a single name binds it by name
  (`exhaustibleUnion {A} {Apart} {Pool₁} …`) or sits in a `module _ {ws : Subgraph}` block,
  which also carries shared explicit arguments (`reachesInto`'s `cl`).
  Generalised arguments come in order of first appearance in the signature.
  A variable clashes with any definition of the same name in the module,
  `where`-local ones and record fields included; hence `r` is not a variable in
  `FairGraph` (the `r` fields of `TerminalIn`, `FairIn`, `FairLoop`). In the
  graph layer `ws` is a variable wherever another argument's type fixes it (a
  `Reaches`, `Loop`, `Circuit`, `FairIn`, `TerminalIn`, `v ∈ ws`, `zs ⊆ ws` or
  `Closed` hypothesis), so a call reads `trailTo t h m`, `reachSeed v mv`;
  it stays explicit where it only occurs under a function (`reachable ws v`,
  `outs ws x`, so also `Sink ws x` and `IsTerminal ws r`), since
  Agda cannot infer it there.
- P-modules: the modules that work over one formula P — `Valuation`, `State`, `Step`,
  `StateGraph`, `Eventuality`, `Taut`, `CompletePC`, `StepLemma`, `Closure`,
  `Lasso`, `Hintikka`, `SccExtract`, `Trace` — take it as a module parameter,
  `module LTL.5-States.Step (P : Formula) where` (with `Formula` imported above
  the header), so P is never written at a call site inside them. A P-module
  opens `LTL.5-States.Common`, `LTL.5-States.Valuation P` and each P-module it uses at P
  (`open import LTL.5-States.State P`), privately, and re-exports nothing:
  applying a module copies its names, so two re-exported copies of `chi`
  would be ambiguous. The exceptions are `Valuation`, the shared base, which
  re-exports `Nodes` at `valEq` and `Orbit` at `Val`; `StateGraph`, which re-exports its
  applications of `Graph` and `FairGraph` at `step`; and `Lasso`, which re-exports `OrbitEval`
  at `assignment`. Code that does not mention P goes in an unparameterised
  module (`Common`, or below layer 5), or an importer opening the
  P-module unapplied would see a spurious P argument. `Decide` works the same
  way one level up: its parameter is the input Q, and it opens the P-modules
  at `¬ Q`. Everywhere else (`Answer`, `Correct`, the other display modules,
  the tests) these modules are opened unapplied, so every name takes its
  formula first (`allStates benAri`, `Lasso (¬ Q) v0`, `decide Q`).
  `LTL.8-Procedures.Everything` re-exports all of them but `Trace` unapplied,
  and those importers import it; `Trace`, display only, is imported by the
  display modules that read it.
- An unparameterised module that has a P-module in scope unapplied must not
  also open one applied, since the two copies of each name clash. A
  parameterised module opens the unparameterised ones it needs, never
  `Everything`.
- Names: prefer a readable name to an abbreviation. Names that follow the notes
  (`Ust`, `chi`, `beta`) stay, with a
  comment at the definition. The search conventions (one recursive function
  with a `with`, named for what it does or returns, not with a `Go` suffix; the
  `subset`/`fin`/`avail`/`next` binders, `x∈` for "x is in the pool") are
  explained above `Inside` in `LTL/1-Lib/Nodes.agda`.
- Comments explain the code as it is today. A module header is about 5–15
  lines: what the module provides and its one or two non-obvious design
  choices. A comment above a definition is 1–4 lines, longer only for a subtle
  proof step. No references to development goals (G1, G2, …), plans, phases,
  checkpoints, or the lemma/theorem numbering of `docs/deciding-ltl.tex`; no history
  ("used to", "now", "before …"), which belongs in git. The labels of axioms,
  rules and conditions — (L0)–(L7), (D1)–(D6),
  (T1)–(T5), (R1), (Ind), (Lin), (Exp), (UExp), (UEv), (PC) — are the code's own
  vocabulary and stay.
- Computational `refl` checks go in `LTL/Tests/`, not in the proof modules:
  `StateTests` (the state space), `DecideTests` (answers and countermodels),
  `PrettyTests` (printed text) or `GraphTests` (the graph layer at `Nat`),
  one section per module tested. A check is named for its formula, then what
  it shows (`bnb-certificate`, `◇p-lasso`, `axG-verdict`); a formula used by
  name is defined in `Formulas`, over `pv qv rv`. `All` imports every test
  module; add a new one there.
- Evaluation cost: Agda's evaluator shares a function's arguments, but not
  repeated subterms or top-level definitions (`allStates`, `Ust`, `atoms P`
  are recomputed wherever they are mentioned). So an expensive term that a
  derivation's formulas mention several times is bound once by `shareEq`
  (`Base`; as in `stepLemma`), keeping its equation unmatched; a test applied
  to many elements is a partial application built once (`step v =
  meetsAll (…)`, `isState = meetsInstances stateInstances`); a value used
  again later is stored (`TerminalIn`'s `component`); a top-level list that a
  function needs for each element, or a search for its pool too, is passed
  in once (`selfContainedIn`, `sccGraphOn`, the sketch's `as`); and a fold
  two consumers read is run once (`certTraced`). `prove` on the Figure 11
  formulas (`tools/show-proof`) is the usual timing.

## Documents

- `docs/proposal.pdf` — thesis proposal (learn LTL, clarify the proof,
  add Until, semantics, readable proofs).
- `docs/deciding-ltl.tex` — the one mathematical note: the specification,
  derived rules, soundness and the bridge, states and transitions, the graph
  theorem, fairness sets, the refutation branch (step lemma, invariant, sink
  and block, closing), the lasso branch (Hintikka), examples, design choices
  and the elimination procedure it replaced, and a map from results to code.
  Every result is tagged with its Agda name. Build with `lualatex` (Unicode
  Agda names) and commit the PDF; update it when a name it cites changes.
- `docs/examples.md` — sample output of `tools/show-proof`.
- `docs/cube-invariants.md` — a design sketch, not implemented: refuting a
  block removal by a smaller invariant than `beta C`.
- `docs/presentation/` — the talk, in Typst with touying (the user's own:
  edit only when asked). `charts.typ` draws its history charts with lilaq.
- `docs/history/` — charts and facts about the repository's history, made by
  `tools/repo-history/` (`collect.py`, `proofsizes.py`, `plot.py`); see its
  README.

## Module index (`LTL/`, in dependency order)

Each layer lives in its own folder, and a module's name follows its path
(`LTL/2-Syntax/Formula.agda` is `LTL.2-Syntax.Formula`). The `LTL/` root holds
only `Statement` and `Main`, what a reviewer must trust. A folder's numeric
prefix is its layer below, so folders sort in dependency order (the prefix is
part of the module name). Layers 1–8 are the procedure and its proof; layer 9,
`9-Display/`, is everything that only shows an answer, and nothing in layers
1–8 or `Main` imports it. `Tests/` and `Benchmarks/`, which only use the
rest, are unnumbered and sort last. Folder names never equal a module name.

0. **Specification** (root) — `Statement` (read-only, see above).
1. **Foundations** (`1-Lib/`) — `Base` (Nat and Bool from `Agda.Builtin`, `Statement`'s Empty and Unit,
   `≡`, `shareEq`); `Prelude` (`≡ⁿ`, Agda's builtin test, `Statement`'s `⊎`, `Σ`, `×`, List from `Agda.Builtin.List`, `∈`, `⊆`,
   `nth`, Boolean connectives (`¬ᵇ ⇒ᵇ ⇔ᵇ ∧ᵇ ∨ᵇ` are `Statement`'s) and all Boolean lemmas, `refuteTrue`, and
   membership in both directions for `++`, `map`, `filter`, `any`, `all`).
   Generic set layer, used by the graph layer at
   any node type: `ListTests` (Boolean tests over lists, `untilList` (Until
   over a list, what `evalAt` scans an orbit with), what the searches
   run on: `decideAll`, `decideAny`, the `null` lemmas); `Subsets` (sets with Boolean membership, kept apart from tests:
   the record `Subset A` with `⟦_⟧`/`test`, `∈ˢ ∉ˢ ⊆ˢ`, `∀[ x ∈ˢ E ]`, the
   algebra `∩ ∪` and its membership lemmas); `Exhaustible`
   (`Apartness A = A -> Subset A`; inductively
   finite sets `Exhaustible Apart Pool`, Coquand–Siles's bar type, built by
   `everyPick`, and their closure lemmas `exhaustibleSubset`, `exhaustibleUnion`;
   all searches recurse on one); `DecEq` (the record `DecEq A` bundling a Boolean
   equality test `_≡ᵛ_` with its soundness and reflexivity; module
   `Membership`: lists decided by the test, `∈ᵛ`, `≢ᵛ`, list difference `∖`,
   and their lemmas, and the sets `singleton v` and
   `listSet xs`, which is `singleton x ∪ listSet ys` at `x ∷ ys` by computation; `Finite eq Pool`, `Exhaustible`
   with `⟦ x ≢ᵛ_ ⟧` as apartness);
   `Nodes` (parameterised by a
   node type and `eq : DecEq Node`, re-exporting `Membership eq`: `Finiteᵛ`
   (`Finite eq`),
   `listFinite`, one point at a time by `exhaustibleUnion`, the hypothesis names (with `Subgraph`), and the algebra of `Inside xs Pool`,
   the bridge from lists to pools: `Inside-⊆`, `Inside-∩`, `Inside-apart`,
   `Inside-∖`). The graph layer, parameterised like `Nodes` and by the
   edge test `G`: `Graph` (trails, the growing search from a set `Seeds`
   (a round tests each vertex against `succsOf acc`), the named
   module `ClosureOf` with `closure` and its facts, and `reachable ws v` as
   an instance of it); `FairGraph` (components; a
   terminal one is the record `TerminalIn`, which stores its `component`,
   what its representative reaches (`componentIs`), and derives the facts
   about it; certificates `Cert`, whose one step
   `cRemove` removes a `TerminalIn` with its `Reason`, `sink` or `unfair`;
   `decideTerminal`, one step of the search, gives a `FairIn` or a `Reason`;
   the search `fairOrCert`, the record `FairLoop` (a fair circuit with a stem), and
   `certFold`, the induction a `Cert` supplies, a fold carrying a property
   `S ws` past each removed component; largest module).
   The P-module `StateGraph` applies both at `G = step` and re-exports them, so
   inside the P-modules their names read `Reaches ws`, `Cert fs ws`, and
   outside they take P first, `Cert (¬ Q) fs ws`.
2. **Syntax and proof system** (`2-Syntax/`) — `Formula` (`Statement`'s datatype,
   the abbreviation `◇` (with `lit`, `⋀`/`⋁`), decidable `≡ᶠ` (equality of the
   formulas' codes as trees, `encode`, injective by `decode-encode`, so only
   those two match on every constructor), the subformula list `sub`); `Skel` (the propositional skeleton: `Statement`'s
   `evalSkel` is the one propositional evaluation, of a reading ρ of the atoms;
   rows `Row As` (one bit per member of `As`, constructors `∅` and `_▸_`, which
   stores its atom: `rowAtoms`), `readingOf`,
   `rowOf`, `lits` (each atom signed by its bit; `chi` is their `⋀`), the truth table `rows`, `rowEq` (the `DecEq` of rows); `nub`, `atoms` (the var, ○, □ and U subformulas), `□Arg`/`○Arg`/`UArg` (the A with X = □ A, resp. ○ A, and the pair (A , B) with X = A U B, by pattern matching);
   `evalSkel-cong` (readings agreeing on the atoms agree on `sub P`),
   `evalSkel-agree` (a compositional reading is its own `evalSkel`); `isTaut`, the
   truth-table test that implies `Tautology` (`isTaut-sound`); schemes:
   `instantiate σ S` puts the i-th formula of σ for `var i`, and an instance
   of a tautology is one, `instantiate-taut`); `SkelLemmas`
   (how `evalSkel` reads `⋁`, `⋀`, literals and implication chains `⇒List`,
   under any reading ρ; `litsRead`; `kSteps`, the (K○) instances that carry a
   chain under ○, with `kStepsRead`; `taut⋁Elim`/`taut⋀Intro`, the
   tautologies behind (L5) and ⋀ introduction; the Boolean side of every pc node);
   `Deriv` (re-exports `Statement`'s `data ⊢_`: the five temporal axioms and
   the two of Until, (UExp) `uexp` and (UEv) `uev`,
   `mp`, `gen`, and `pc`, the only propositional rule, whose side condition
   `Tautology` the procedure proves directly (`LTL.5-States.Taut`), or by
   `pcScheme` at an instance of a scheme checked by `isTaut` and refl, and
   `tautologyHolds` reads back).
3. **Derived rules** (`3-Rules/`) — `Prop` (the
   propositional rules the proof uses, each one pc node at a scheme over
   `a b c d` closed by modus ponens: `⇒Trans` (L1), `combine`,
   `∧Fst`/`∧Snd`, `⇔Fwd`/`⇔Bwd` (the halves of a biconditional),
   `¬⊥`, `refute` and `modusTollens`, and `refuteUnder`/`contradictUnder`,
   refutations under a hypothesis;
   and `mpChain`, modus ponens along an implication chain `⇒List`; and
   `mergePC`, which folds a pc node with no premises into the pc node using
   it, so a derivation proves the same formula with fewer lines); `Temporal` (D1–D6 as the proof uses them, the parts of (Exp) `□Elim`/`□○`/`□○□`/`□Unfold`, `kStepsDerivable`,
   `indRule`, `expConv`, and `¬□Persist`, the derivation of (T3); under a
   boxed hypothesis `□Twice`, `stepUnder`, `indUnder`, and `¬○⊥`; for Until
   the halves `uexpFwd`/`uexpBwd` of (UExp), the state instances `uNow`,
   `uLocal`, and `uPersist`/`¬uPersist`, the derivations of (T4)/(T5)).
4. **Semantics on lassos** (`4-Semantics/`) — `Orbit` (positions `(s , rest)`,
   `nextPos`, forward orbits; parameterised by the state type, mirroring
   `Statement`'s `Position`/`step`); `OrbitEval` (Boolean `evalAt` at positions,
   □ over the forward orbit, U as `untilList` (`ListTests`) scanning it in
   order, `evalU-unfold`, `evalU-witness` and its converse `evalU-intro`, and soundness; any state type,
   read by `read`).
5. **States and transitions** (`5-States/`) — `Common`
   (the formula-independent base of the
   P-modules: re-exports `Temporal`, `SkelLemmas`, `ListTests`, `Subsets` and
   `Exhaustible`, and defines the two kinds of eventuality, `data Eventuality`
   with `ev□ A` (¬ □ A) and `evU A B` (A U B)); P-modules `Valuation` (the valuations `Val = Row (atoms P)`, so a
   valuation's type names its formula; `holdsIn v = evalSkel (readingOf v)`,
   what v makes true; `valEq`, and `Nodes` at `valEq` and
   `Orbit` at `Val`, re-exported); `State` (a valuation is a row of bits over
   `atoms P`, read by `holdsIn`, so it respects the connectives by construction and
   one condition makes it a state, the state condition: v makes every
   member of `stateInstances` true (`□ A ⇒ A` for A in `boxes`,
   `B ⇒ A U B` and `A U B ⇒ A ∨ B` for (A , B) in `untils`; `InstanceKind`
   says which, `instanceDerivable` derives each, and
   `stateConditionDerivable` their conjunction `stateCondition`, the one
   premise the tautologies of `Taut` take for them);
   `isState`, `States = ⟦ isState ⟧` the set of states and `inStates-at` the
   condition read off a member;
   `boxes`, `nexts` and `untils` (the arguments of □, ○ and U), `allStates`, `chi` (a literal per atom), `beta`); `Step` (what a step from v
   demands of its successor as literals, `demands v`: `nextDemand` over
   `nexts`, `boxDemand` over `demandedBoxes`, `untilDemand` over
   `demandedUntils`, the last two `litOf`; `step v w` is that w makes them all
   true (`step v` is a test built once, from the atoms v stores,
   `demandsOver (rowAtoms v) v`; `stepMeets`/`meetsStep` read it as
   `demands v`); `kindwise` builds such a list kind by kind and `forKinds`/`forDemands`
   show a property of every member; the `transitions` of v, one theorem per
   demand saying it holds next, the demand's justification in the proof
   system (`nextTransition`, `boxTransition`, `untilTransition`, built by
   `transitionOf`,
   with only the premises the rule needs, `boxPremises`/`untilPremises`);
   T1–T5 read back as `nextKept`, `boxKept` ((T2), (T3)) and `untilKept`
   ((T4), (T5)); `carry` (T2));
   `StateGraph` (`Graph` and `FairGraph` at `step`, re-exported: the successors
   of v inside us are `outs us v`, a successor-free state is `Sink us v`, walks
   are `Trail v zs w`);
   `Eventuality` (everything about eventualities, and its header says what one
   is: ¬ □ A, one per A in `boxes`, or A U B, one per (A , B) in `untils`,
   listed in `eventualities`, with `Indexed e` the membership behind e;
   the tests `pending e v` (□ A fails, resp. A U B holds) and
   `fulfilled e v` (A fails, resp. B holds); `persist` ((T3), resp.
   (T4)) and `trailPersist` along
   a walk; the fairness sets `evPred`/`evPreds` ("not pending, or fulfilled")
   with their two readings, `evWitness` (inside: fulfilled, for the lasso)
   and `evMiss` (outside: pending and unfulfilled, for the block case));
   `Taut` (Boolean facts about chi/beta under any reading ρ, the side conditions
   of the pc nodes: `skelRow`, `stepSkel` (skelRow meets the demands ρ
   meets, so it is a successor), `chiReads`, `litOfTrue`, `tautProj`,
   `tautStep` (the state condition and the demands imply any T that beta of
   the successors implies), `tautTransitions` (the step lemma's one pc node, over
   `stepPremises`), `tautSucc`/`tautJoin`/`tautInto` (refuted lists combined
   by a covering, `Covers`), `tautClose`);
   `CompletePC` (`betaElimPC` (L5) and `closePC`: a refutation of beta of a
   list holding `Ust` refutes P, and so proves any C that ¬ P implies, state
   completeness relativised to `Ust`); `StepLemma` (`chiProj` and `chiLit`,
   `stepLemma v T : Tautology (beta (outs allStates v) ⇒ T) -> ⊢ chi v ⇒ ○ T`,
   aimed at the T its removal needs: one pc node
   `tautTransitions`, its premises the transitions of v (each (T1)–(T5) at
   one atom), the
   (K○) instances `kSteps` and the pc node `tautStep` under ○, with the
   demands and transitions of v bound once by `shareEq`; a transition is the
   same theorem for every state with the same bits).
   The explored states, in the same folder: `Closure` (`Ust`: `Graph`'s
   `ClosureOf` at `step` over `allStates`, applied once as `UstSearch`, seeded
   by `withP`, the valuations containing `P`, on the pool
   `listFinite allStates`; its members are states, `ustInStates`,
   reached from a seed, `ustSeeded`, and from one inside `Ust`, `ustSeedTo`;
   a P-module).
   The elimination procedure of the original development is not formalised:
   the SCC search replaces it, and countermodels live in `Ust`.
6. **Lasso countermodel branch** (`6-Countermodel/`, all P-modules) —
   `Lasso` (`Lasso v0` is `FairGraph`'s `FairLoop evPreds Ust v0`, no
   separate record; `circuitFair`,
   fairness at the base point r read off the circuit's witnesses; valid
   positions, preserved along a loop by the named module `ValidAlong lp`,
   with `loopPos` the loop's head as in `Statement`'s `Lasso`,
   `lassoLoop`, `lassoStem` (the states after v0 up to r; the cycle follows) and `startValid`; and `OrbitEval` at `Val`, giving
   `evalAt` and `eval`);
   `Hintikka` (`globalFulfil` and Hintikka's lemma, all over one
   `Circuit evPreds Ust r`; its U case unfolds, by induction on the iterate
   where B comes, resp. along the finite scan, with (T4) and (T5)).
7. **SCC certificates** (`7-SCC/`, P-modules applying `FairGraph`'s
   theorem to the state graph): `SccExtract` (`certRefutesP C`: a certificate
   refutes P, and so proves any C that ¬ P implies, by `certFold` carrying
   the record `Removed ws` (the states of
   `Ust` outside ws, listed as `done`, with one derivation of
   `□ ¬ beta done`), then `closePC`; each removal gives a `Removal` (what is
   known after it, and its step lemmas as `StepNote`s); a removal whose
   states step only among themselves in the whole state graph
   (`selfContained`, `selfContainedIn` with the state list passed in) is refuted outright (`sinkOutright`, `blockOutright`,
   joined by `removeOutright`), any other under the hypothesis, joined to
   `done` by `removeBy`, so every
   derivation is used once; its two cases `sinkStep`, a sink, and
   `blockStep`/`blockRef`, a block where every state implies some X and
   ¬ □ X (the record `Missed`): X = A for ¬ □ A, X = ¬ B for A U B by (UEv).
   The fold starts from `Fresh Ust` (nothing removed, `Known ws = Removed ws
   ⊎ Fresh ws`), and the first removal is always refuted outright
   (`firstSink`, `firstBlock`), and `closeKnown` concludes from what is known
   at the end; `sccGraph` is the search on Ust, through `sccGraphOn`, which
   names Ust once; a `Removal` keeps its step lemmas and refutation, which
   the proof does not read again, so that `Trace` (layer 9) can print the
   very derivations the proof uses).
8. **Decision procedure** (`8-Procedures/`) — `Answer`
   (`Countermodel`, the procedure's own countermodel, kept apart from
   `Statement`'s `LassoCountermodel`; `isProof` with `proofFrom` and `countermodelFrom`:
   only what `decideCorrect` uses);
   `Decide` (parameterised by the input Q: `provableSCC`, `certRefutesP` at
   Q by `dneTaut`, merged by `mergePC`, through `provableKnown`, which
   concludes from a fold's end, and `decide`); `Everything` (re-exports
   all of the above unapplied, for importers; nothing for display); `Correct` (imports
   `Everything`; the bridge: on a `Statement` lasso that starts at `pos0` and
   loops back to `loop` (the record `ReadsAs L loop pos0`), `evalAt` is `Statement`'s `⊨` (`evalAt-holds`,
   `holds-evalAt`); `⊢-valid`, `toCountermodel`, `cmUnderivable`,
   `decideCorrect`, and the corollaries `deriveComplete` and
   `countermodelComplete`). At the root: `Main` (`statement :
   Statement.Statement`, the obligations met; `--safe` is coinfective, so
   checking it checks everything).
9. **Display** (`9-Display/`, off the proof path: nothing in layers 1–8
   or `Main` imports it) — `Inspect` (for `Pretty`, tests and benchmarks:
   `cmStem`, `cmCycle`, `cmTrace`, `cmShape`, `derivCounts`); `Trace` (a
   P-module: `certTraced` runs `SccExtract`'s fold with the same removals
   (`sinkStep`, `blockStep`, `firstSink`, `firstBlock`) and notes each as a
   `RemovalNote`: its states, reason (`Why`), the states removed before it,
   its step lemmas, whether it was refuted outright, the pieces of a block's
   refutation (X, and each state's X and ¬ □ X) and the refutation itself;
   with what is known at its end, so a printer takes notes and conclusion
   from one fold; `certTrace` is the notes alone); `Outline` (for `Pretty`: a
   certificate's derivation cut into sections, the state condition, the
   transitions (`transitionNotes`, `StepLemma`'s transitions with their
   `TransitionKind`, what each is about, from the public
   `nextTransitionDerivable`, `boxTransitionDerivable` and
   `untilTransitionDerivable`; noted in words by `transitionWordsAt`; a
   transition A ⇒ A, `trivialTransition`, is left
   out), one section per removal
   (`certTrace`: its step lemmas, the block's pieces, its refutation and the
   join to the states removed before), and the conclusion, each merged by
   `mergePC` as `decide`'s derivation is; an item that applies one of the
   recurring derived rules (`Rule`: step, sink, block and join, each plain
   or under the hypothesis □ ¬ D) carries the rule, its premises and the
   letters its appendix entry uses);
   `Pretty` (`prove`, `proveFlat`, `proveTree`,
   `proveLines`: decide results as numbered Hilbert proofs, trees, or lasso
   countermodels, rendered to `Agda.Builtin.String`; this is why `Base` takes
   `Nat` from `Agda.Builtin.Nat`). A numbered proof prints a pc node with the
   modus ponens that discharge its premises as one line, `PC i, j`; keeps
   only the lines the conclusion rests on (`keptLines`), renumbered; folds an
   axiom instance cited once into the citing line (`PC 4, K○, Exp`); and
   names the characteristic formula of each state χᵢ and each disjunction
   of them, a set of states, βⱼ (`Named`), with what each set is. Both
   prints open with the proof's size (`sizeLine`). `prove` continues with a
   sketch (the states as a table of the atoms that tell them
   apart, where each steps, why each removal goes), then lays out
   `Outline`'s sections under headings; a use of a derived rule, or of a
   transition with a longer derivation, is one line citing its
   premises (`[step] 8, 9, 7`, the name bracketed; styled by `tools/show-proof` on a terminal and in `--html`), and each rule is derived once, in an
   appendix, at one of its uses, with letters (χ, C, D, X) for what changes
   from use to use; `proveFlat` prints the same derivation as one list.
   Values used twice are passed as arguments, not bound in a `where`
   block, which Agda's evaluator recomputes at each use.
   `tools/show-proof` runs it from the terminal via `agda --interaction-json`;
   `--html FILE` also writes a page whose parts and rule derivations fold,
   with each citation a link.

Unnumbered, after the layers: **tests and benchmarks** — in `Tests/` (fast):
   `Formulas` (every named example formula, definitions only, opened by `tools/show-proof`: the
   small examples `benAri`, `◇p`, `bnb`, the Until targets `uEv`, `uMono`,
   `uUnfold`, `uConv`, `eventuallyTogether`, and the 46 of Schmitt &
   Goubault-Larrecq Fig. 11, `axT` … `axK5`); `Readouts` (results as plain
   data for `refl`: `certShape`, `sccShape`, `cmLasso`); `GraphTests`
   (`Graph`'s and `FairGraph`'s checks, at `Node = Nat`); `StateTests`
   (sub, atoms, rows, states, successors, `Ust`); `DecideTests`
   (certificates, verdicts, derivation sizes, exact lassos and traces,
   `decideCorrect`'s answers); `PrettyTests` (the printer's exact text);
   `All` (imports the four test modules). In `Benchmarks/` (slow):
   `KnownVerdicts` (`decide` on the 46 Fig. 11 formulas against the
   figure's verdicts, two countermodels read off, and `axK5fwd`);
   `WorkedExample` (`eventuallyTogether`, `F a ∧ F b → F(a∧b)`, against a
   course's hand analysis).

## Reviewing

The user reviews the proof top down from `statement` (`LTL/Main.agda`) and bottom up from
the foundations, refactoring along the way. `tools/proof-map` (see README)
prints the dependency tree in either direction and keeps
the review marks in `docs/review.tsv`. Mark a definition (`tools/proof-map
done NAME`) only once the user says they are satisfied with it, after any
refactor of it, and commit the ledger along with that refactor. The user may
also tick definitions in the VS Code extension `tools/vscode-proof-map`,
which writes the same ledger. After a refactor, `/rereview`
(`.claude/skills/rereview/`) triages the stale marks into groups; accept
(`tools/proof-map accept`) only the groups the user names.

## Public API

- `decide` (`LTL/8-Procedures/Decide.agda`) — of type
  `(Q : Formula) -> ⊢ Q ⊎ Countermodel Q` (`LTL/8-Procedures/Answer.agda`).
- `decideCorrect` (`LTL/8-Procedures/Correct.agda`) — the same procedure as a
  `Statement.DecisionProcedure`.
- `statement` (`LTL/Main.agda`) — all of `Statement`'s obligations.

## How Until is handled

`Statement` gives `A U B` its `⊨` clause (some k with B at k and A before)
and two axioms: (UExp) `A U B ⇔ B ∨ (A ∧ ○ (A U B))` and (UEv)
`A U B ⇒ ◇ B`, which makes Until the least solution of its unfolding. The
rest mirrors □:

- `A U B` is an atom of the skeleton, and a state carries a bit for it. The
  one-instant parts of (UExp) are state instances (`B ⇒ A U B`,
  `A U B ⇒ A ∨ B`), its ○ parts the transitions (T4) and (T5).
- `A U B` is a second kind of eventuality (`evU`), pending where it holds and
  fulfilled where B does, with fairness set `¬ (A U B) ∨ B`. (T4) is its
  persistence, as (T3) is for ¬ □ A.
- A block where it stays pending is refuted by the same `blockRef` as
  for □, with X = ¬ B: the invariant implies □ ¬ B by (Ind), and A U B
  implies ¬ □ ¬ B by (UEv).
- On a lasso, `evalAt (A U B)` scans the orbit in order; `evalU-unfold` is
  (UExp) there, and Hintikka's U case and `Correct`'s bridge unfold along
  it.
