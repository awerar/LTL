---
name: rereview
description: Triage the out-of-date review marks of the LTL proof (tools/proof-map) - explain what changed in each stale definition, judge where marks of renamed or removed definitions went, and group everything by cause and risk so the user can re-accept whole groups. Use when the user asks to re-review, triage stale reviews, or types /rereview.
---

# Re-review: triage the out-of-date review marks

The user reviews the proof with `tools/proof-map` (see README, "Reviewing the
proof"). After a refactor many marks go out of date. Your job is to read every
change, explain it, and group the changes so the user can accept many at once.
**You never mark anything yourself**: the user accepts groups (in VS Code, or by
naming them in chat), per the "Reviewing" rule in CLAUDE.md.

## 1. Gather

```sh
tools/proof-map stale --json > _build/proof-map-stale.json
```

This runs Agda. If Agda fails, tell the user: the map is then the last checked
state, and a triage of a broken tree is not worth much. The JSON has:

- `stale`: each definition whose code changed since its review, with
  `qname`, `name`, `path`, `line`, `reviewed` (its source then) and
  `current` (its source now), `changedWords` (the words that differ), and
  `usedBy` (how many definitions use it).
- `orphans`: marks whose definition no longer exists, with the old `name`,
  `reviewed` (its source then), and `path` (its file now, following file
  renames; null if the file is gone). `renamedTo` is set only when a
  definition has exactly the reviewed code under a new name. Otherwise
  deciding where it went is your job.

Read the JSON with `jq` or Python rather than in full; it can be large.

## 2. Judge each item

For a **stale definition**, compare `reviewed` and `current`:

- Whether the **statement** (the type signature) changed, or only the proof or
  body. A changed proof of an unchanged statement is checked by Agda.
- Whether the change comes from a definition it uses: a rename, a new argument
  order, or a different hypothesis shape. For a name in `changedWords`, look
  it up with `tools/proof-map show NAME --src` or `git diff -- <file>`.
- Whether the meaning changed: new or removed hypotheses, a different
  conclusion, a different algorithm.

For an **orphan** (a mark whose definition is gone), find where it went:

- Search the current file at `path`, and the files it may have moved to
  (`git status`, `git diff -M --stat HEAD`, `grep -rn`), for a definition with
  the same role as `reviewed`.
- If one is found, it is a rename: set `renamedTo` to its qualified name
  (`LTL.<folder>.<Module>.<name>`).
- If none is found, it was removed or merged: set no `renamedTo`, and say in
  the summary where its role went, if anywhere.

## 3. Group and write the triage

Group items by **shared cause**: one rename (`All → Inside`), one refactor
(seeding by `singleton v` instead of `(v ≡ᵛ_)`), or one lemma changing shape.
Stale definitions and orphans of the same cause belong in one group: a renamed
definition's old mark, together with the users that only follow the new name.
Prefer a few large, coherent groups over many small ones. Do not merge
unrelated changes just to make a group bigger. Give each group a risk:

- `low`: the statements are unchanged, or only renamed or reordered; or a
  definition was renamed with the same meaning. Accepting is safe.
- `medium`: the statements changed in a way that should be equivalent, such
  as an abbreviation unfolded, a hypothesis generalised, or a definition
  merged into another.
- `high`: the meaning may have changed. Each high item's summary says what to
  check.

Write `_build/proof-map-triage.json` (or `$PROOF_MAP_TRIAGE` if set):

```json
{"created": "YYYY-MM-DD",
 "groups": [
  {"id": "all-to-inside",
   "title": "All Pool xs → Inside xs Pool",
   "risk": "low",
   "why": "One sentence on the shared cause and why the risk is what it is.",
   "items": [
    {"qname": "LTL.1-Lib.Graph.wanted", "summary": "only follows the rename"},
    {"qname": "LTL.1-Lib.Nodes.All", "renamedTo": "LTL.1-Lib.Nodes.Inside",
     "summary": "renamed, arguments swapped"},
    {"qname": "LTL.1-Lib.Exhaustible._∩_", "renamedTo": null,
     "summary": "moved to Subsets as ∩ on predicates"}]}]}
```

- `id` is a short kebab-case slug. The user may type it.
- `summary` is one line of at most about 80 characters, about this item.
- Every stale definition and every orphan from the JSON goes in exactly one
  group. One you cannot judge goes in a `high` group that says why.
- Leave out `digest`. Then stamp the file, which records the current code of
  each item so that later edits take an item out of the triage:

```sh
tools/proof-map triage --stamp
```

Fix any "unknown names" it reports: these are wrong `renamedTo` names.
`tools/proof-map triage` prints the result.

## 4. Report

In chat, list the groups by risk, low first: id, title, number of items, and
the one-line why. List the high-risk items each with what to check. Then tell
the user how to accept:

- in VS Code: the **Changed since review** view now shows the groups, with
  **Accept Group** on each (and Undo afterwards);
- in chat: say for example "accept low" or "accept all-to-inside reach-seed".

Only when the user names groups (or a risk level) in chat, run:

```sh
tools/proof-map accept <group-id | low | medium | high>...
```

Accepting a group does the following:
- it re-marks its stale definitions;
- for an orphan, it removes the old mark and marks the definition it was renamed to, which keeps the note;
- it then re-marks every user whose only change is the rename.

Items changed since the triage are skipped, and the output names them. Never
accept a group, or a risk level, that the user did not name.
