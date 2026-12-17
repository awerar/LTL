# Proof Map for VS Code

This folder is a small VS Code extension, a front end to
[`tools/proof-map`](../proof-map) (see
[the tools README](../README.md#reviewing-the-proof-with-proof-map)). It
needs no npm packages or build step. It adds:

- a **Proof Map** view in the activity bar: the tree under the root, with a
  checkbox per definition (ticking it runs `done` or `undo`), the number of
  open definitions below each node, and a filter that hides fully reviewed
  subtrees. Right-click a node to focus on its branch (*Focus on This
  Branch*, also in the editor's context menu for the definition at the
  cursor) or to add a note. While focused, the tree, both next lists and the
  status bar count cover only that branch, and the view shows where it sits
  (`statement › decideCorrect › decide › provableSCC`). The go-to-file button in each
  view's title, or a click on the status bar count, opens the focused
  definition. To unfocus, use the × button in any view's title or beside the
  status bar count, *Unfocus* in the editor's context menu, or *Proof Map:
  Unfocus* in the command palette.
  *Show Users* switches the tree to the definitions that use a node, upwards
  (as `tree --up`); the home button returns to the main tree.
- **Next, top down** and **Next, bottom up** lists (`next` and `next --up`),
  grouped by branch the same way, each entry showing its weight.
- above each definition in an Agda file, its review status (click to toggle),
  how many definitions it uses (click to reveal it in the tree) and how many
  use it (click for its users). The editor's context menu has *Reveal in
  Proof Map* and *Show Users*.
- at the top of each Agda file, how many of its definitions are reviewed:
  click the count to list the rest and jump to one, or *mark all*. *Mark
  File Reviewed* is also in the explorer's, the editor tab's and the tree's
  context menus, with an Undo button afterwards; *Remove File's Review
  Marks* asks first.
- to find what is left in a file: `Alt+N` and `Alt+P` (*Go to Next/Previous
  Unreviewed Definition*) move the cursor through the definitions not yet
  reviewed, or changed since, wrapping around at the ends; *List Unreviewed
  in This File…* (the editor's, the tab's and the explorer's context menus)
  lists them; and each open definition has a blue mark in the scroll bar.
- in the explorer and on editor tabs, a badge per Agda file and folder: the
  number of open definitions (`9+` beyond 99), a green `✓` when all are
  reviewed, a yellow `~` when some changed since their review; the tooltip
  gives the counts. Partly reviewed files keep git's colours. The setting
  `proofMap.explorerBadges` turns this off.
- the overall count in the status bar; its tooltip gives the number of open
  definitions between reviewed ones.
- out-of-date reviews, shown clearly: a **Changed since review** view
  (only when there are some, with a count badge) lists definitions whose
  code changed since their review, and marks of definitions that no longer
  exist. Click an entry to open it; a mark whose definition was renamed is
  matched, by its reviewed code, to the likely new name, which a click opens
  (right-click to remove the old mark). In the editor only what changed
  since the review is marked: changed text on a yellow background, a dashed
  line where lines were removed, the reviewed text on hover, and a mark in
  the scroll bar. This compares with a copy of each reviewed definition that
  `proof-map` keeps in `_build/proof-map-reviewed/` (or, failing that, with
  git); without either, only the name is marked. In the tree their names are
  highlighted and described as changed; the status bar turns yellow with
  the count and opens the view. Ticking a checkbox, or the CodeLens above
  the definition, marks it reviewed again.
- after `/rereview`, the **Changed since review** view shows Claude's triage:
  *Low risk*, *Medium risk* and *High risk* headers, each holding its
  groups. A group opens with Claude's reason, then its old marks as where
  they went (`All → Inside`, `Pred (removed)`), then its changed
  definitions, each with a one-line summary and its module (the summary is
  also in the editor's hover on the change). The ✓✓ button re-marks a group,
  or every group under a risk header, with Undo afterwards; what changed
  since the triage stays under *Not triaged*. The view's sparkle button
  copies `/rereview` for Claude Code.
- the **Re-review** tab (the preview button on that view, or *Proof Map:
  Open Re-review Tab*): the same triage with the room of an editor. Each
  risk level and group is a card with Claude's full reason and Accept
  buttons; each item shows its summary and module, opens on a click, and
  unfolds a diff of the definition as reviewed against now, the changed
  words marked. A filter narrows everything by name, summary or module.
  Without a triage it lists the out-of-date reviews one by one.
- *Show Diff Against Review* opens VS Code's side-by-side diff of a stale
  definition (or a vanished one against its new name) as reviewed and now:
  from the tab (↗), the view (inline), the `diff` CodeLens above a stale
  definition, or the editor's context menu.

The map is rebuilt when an `.agda` file is saved and when `docs/review.tsv`
changes. If Agda fails, the last checked state is shown, with a warning.
To install it, run *Developer: Install Extension from Location…* from the
command palette and choose `tools/vscode-proof-map`. `test/run` drives the
extension in a separate, windowless VS Code instance (`test/suite.js`), on a
copy of the ledger.

`screenshots/run` takes the presentation's pictures of the extension the
same way: for each scene in `screenshots/scenes.json` (which views to show,
which branch to focus on, which definition to open), it sets the scene up
in a windowless VS Code on a copy of the ledger and saves it to
`docs/presentation/review-SCENE.png` (`screenshots/run stale` for one
scene). It needs Node 22 or later.
