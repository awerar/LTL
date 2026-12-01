// Drives the extension inside VS Code and writes a report to
// $PROOF_MAP_TEST_OUT. Run it with test/run, which starts VS Code without a
// window and gives the test a copy of the ledger in PROOF_MAP_LEDGER (the
// test marks and unmarks definitions, and restores the ledger afterwards).

const vscode = require('vscode');
const assert = require('assert');
const fs = require('fs');
const path = require('path');

exports.run = async () => {
  const out = [];
  const log = s => out.push(s);
  const folder = vscode.workspace.workspaceFolders[0].uri.fsPath;
  // A copy of the ledger (see PROOF_MAP_LEDGER in tools/proof-map) when given.
  const ledger = process.env.PROOF_MAP_LEDGER || path.join(folder, 'docs', 'review.tsv');
  const before = fs.existsSync(ledger) ? fs.readFileSync(ledger, 'utf8') : null;
  let failed = false;
  try {
    const ext = vscode.extensions.all.find(e => e.packageJSON.name === 'proof-map');
    const api = await ext.activate();
    await api.refresh(true);
    const data = api.data;
    assert(data && data.defs[data.root], 'no data for the root');
    log(`root ${data.root}; ${Object.keys(data.defs).length} definitions; agdaError ${!!data.agdaError}`);

    // The tree: root, its children, and every node reachable by expanding.
    const [root] = api.tree.getChildren();
    const it = api.tree.getTreeItem(root);
    log(`root item: ${it.label} | ${it.description} | checkbox ${it.checkboxState} | collapsible ${it.collapsibleState}`);
    log('children: ' + api.tree.getChildren(root).map(k => {
      const l = api.tree.getTreeItem(k).label;
      return l.label || l;   // a stale name is a highlighted label
    }).join(', '));
    const seen = new Set();
    const ids = new Set();
    const walk = el => {
      const item = api.tree.getTreeItem(el);
      assert(!ids.has(item.id), `duplicate id ${item.id}`);
      ids.add(item.id);
      if (seen.has(el.qn)) return;
      seen.add(el.qn);
      for (const c of api.tree.getChildren(el)) walk(c);
    };
    walk(root);
    // The tree does not expand into Base and Prelude, which are folded; the
    // root is shown but not counted when untracked (Main's statement).
    const below = Object.values(api.data.defs).filter(d => d.belowRoot && !d.folded).length +
      (api.data.defs[data.root].belowRoot ? 0 : 1);
    log(`folded (Base, Prelude) under the root: ` +
      Object.values(api.data.defs).filter(d => d.belowRoot && d.folded).length);
    log(`expanded ${seen.size} distinct definitions (belowRoot: ${below}), ${ids.size} items`);
    assert.strictEqual(seen.size, below);

    // CodeLenses land on the line that starts each definition.
    const files = [...new Set(Object.values(data.defs).map(d => d.path))];
    let total = 0;
    const off = [];
    for (const f of files) {
      const uri = vscode.Uri.file(path.join(folder, f));
      const doc = await vscode.workspace.openTextDocument(uri);
      const lenses = await vscode.commands.executeCommand('vscode.executeCodeLensProvider', uri);
      for (const l of lenses.filter(l => l.command && l.command.command === 'proofMap.toggleReview')) {
        total++;
        const d = api.data.defs[l.command.arguments[0]];
        const text = doc.lineAt(l.range.start.line).text.trim().replace(/^(data|record|pattern)\s+/, '');
        const name = d.name.replace(/@\d+$/, '');
        const ok = name.startsWith('open ')
          ? /^(open|module)\s/.test(text) && text.includes(name.slice(5))
          : text.startsWith(name);
        if (!ok) {
          off.push(`${f}:${l.range.start.line + 1} ${d.name}: "${text.slice(0, 50)}"`);
        }
      }
    }
    log(`lenses: ${total} in ${files.length} files; not on the definition's line: ${off.length}`);
    off.slice(0, 15).forEach(s => log('  ' + s));

    // Marking, the next list, toggling and revealing.
    await api.mark([data.root], true, 'extension test');
    assert.strictEqual(api.data.defs[data.root].status, 'done');
    log('after mark: root checkbox ' + api.tree.getTreeItem(api.tree.getChildren()[0]).checkboxState +
      '; next: ' + api.next.getChildren().map(e => api.next.getTreeItem(e).label + ' (' +
        api.next.getTreeItem(e).description + ')').join(', '));
    await vscode.commands.executeCommand('proofMap.toggleReview', data.root);
    log('after toggle: ' + api.data.defs[data.root].status);
    assert.strictEqual(api.data.defs[data.root].status, 'open');

    const deep = Object.keys(api.data.defs).find(k => api.data.defs[k].name === 'sccGraph');
    await vscode.commands.executeCommand('proofMap.tree.focus');
    await api.reveal(deep);
    log('revealed: ' + api.treeView.selection.map(e =>
      e.path.map(q => api.data.defs[q].name).join(' > ')).join(' | '));
    assert.strictEqual(api.treeView.selection.length, 1);

    await vscode.commands.executeCommand('proofMap.showOpenOnly');
    await vscode.commands.executeCommand('proofMap.showAll');

    // Bottom up, and where the two directions meet.
    const val = Object.keys(api.data.defs).find(k => api.data.defs[k].name === 'Val');
    const upBefore = api.nextUp.getChildren().length;
    await api.mark([data.root, val], true);
    const up = api.nextUp.getChildren().map(e => api.nextUp.getTreeItem(e));
    log(`bottom up: ${upBefore} before, ${up.length} after marking Val; first: ` +
      up.slice(0, 3).map(i => `${i.label} (${i.description})`).join(', '));
    const weights = api.data.frontierUp.map(k => api.data.defs[k].above);
    assert(weights.every((w, i) => i === 0 || weights[i - 1] >= w), 'bottom up not ranked');
    const opens = api.data.frontier.map(k => api.data.defs[k].open);
    assert(opens.every((w, i) => i === 0 || opens[i - 1] >= w), 'top down not ranked');
    log('top down: ' + api.next.getChildren().slice(0, 3).map(e =>
      `${api.next.getTreeItem(e).label} (${api.next.getTreeItem(e).description})`).join(', '));
    log(`between: ${api.data.between.length}`);
    assert(api.data.between.length > 0, 'nothing between root and Val');
    assert(!api.data.frontierUp.includes(val));

    // Users mode: the tree shows who uses closure, upwards.
    const closure = Object.keys(api.data.defs).find(k => api.data.defs[k].name === 'closure');
    await api.showUsers(closure);
    const [top] = api.tree.getChildren();
    log(`users of ${api.tree.getTreeItem(top).label}: ` +
      api.tree.getChildren(top).map(k => api.tree.getTreeItem(k).label).join(', ') +
      ` | message: ${api.treeView.message}`);
    assert.strictEqual(top.qn, closure);
    await vscode.commands.executeCommand('proofMap.resetRoot');
    assert.strictEqual(api.tree.getChildren()[0].qn, data.root);
    await api.mark([data.root, val], false);

    // Branch groups hold exactly the next list.
    for (const [name, prov, list] of [['down', api.next, api.data.frontier],
      ['up', api.nextUp, api.data.frontierUp]]) {
      const tops = prov.getChildren();
      const all = tops.flatMap(t => [t.qn, ...prov.getChildren(t).map(c => c.qn)]);
      const listed = new Set(list);
      const extra = all.filter(q => !listed.has(q));   // reviewed branch headers
      assert(extra.every(q => api.data.defs[q].status === 'done' ||
        api.data.branches.some(b => b.branch === q)), `${name}: stray items`);
      assert(list.every(q => all.includes(q)), `${name}: items missing from groups`);
      log(`${name} groups: ` + tops.map(t => `${api.data.defs[t.qn].name}` +
        (t.group ? ` (+${t.group.length})` : '')).join(', '));
    }

    // Focus on a branch: the lists stay inside it, with a breadcrumb.
    const pscc = Object.keys(api.data.defs).find(k => api.data.defs[k].name === 'provableSCC');
    await api.setFocus(pscc);
    assert.strictEqual(api.data.root, pscc);
    assert(api.data.frontier.every(k => api.data.defs[k].belowRoot));
    log(`focus: ${api.treeView.message} | next: ${api.nextView.message} | ` +
      `${api.data.frontier.length} next, ${api.data.frontierUp.length} bottom up`);
    assert(/statement › decideCorrect › decide › provableSCC/.test(api.treeView.message));
    await vscode.commands.executeCommand('workbench.action.closeAllEditors');
    await vscode.commands.executeCommand('proofMap.goToFocus');
    const ed0 = vscode.window.activeTextEditor;
    const went = ed0 && `${path.relative(folder, ed0.document.uri.fsPath)}:${ed0.selection.active.line + 1}`;
    log(`go to focus: ${went}: ${ed0 && ed0.document.lineAt(ed0.selection.active.line).text.trim().slice(0, 40)}`);
    assert(ed0 && ed0.document.lineAt(ed0.selection.active.line).text.startsWith('provableSCC'));
    await vscode.commands.executeCommand('proofMap.resetRoot');
    assert.strictEqual(api.data.root, data.root);

    // The same from the editor: the definition at the cursor.
    const d = api.data.defs[pscc];
    const ed = await vscode.window.showTextDocument(
      await vscode.workspace.openTextDocument(path.join(folder, d.path)));
    const at = new vscode.Position(d.line, 0);   // the line after its signature
    ed.selection = new vscode.Selection(at, at);
    await vscode.commands.executeCommand('proofMap.setRoot');
    log(`focus from the editor at ${d.path}:${d.line + 1}: ${api.data.defs[api.data.root].name}`);
    assert.strictEqual(api.data.root, pscc);
    log(`unfocus button: ${api.unfocusItem.tooltip}`);
    await vscode.commands.executeCommand('proofMap.unfocus');
    assert.strictEqual(api.data.root, data.root);
    assert.strictEqual(api.treeView.description, undefined);
    log(`after unfocus: root ${api.data.defs[api.data.root].name}, tree message ${api.treeView.message}`);

    // An out-of-date review: its own view, an editor highlight, a warning.
    await api.mark([data.root], true);
    const text = fs.readFileSync(ledger, 'utf8').split('\n').map(l =>
      l.startsWith(data.root + '\t') ? l.replace(/\t[0-9a-f]{12}\t/, '\t000000000000\t') : l);
    fs.writeFileSync(ledger, text.join('\n'));
    await api.refresh(false);
    assert.strictEqual(api.data.defs[data.root].status, 'stale');
    const staleItems = api.staleList.getChildren();
    const rootItem = api.staleList.getTreeItem(staleItems.find(e => e.qn === data.root));
    const orphanCount = staleItems.filter(e => e.orphan).length;
    log(`stale view: ${staleItems.length} items (${orphanCount} no longer exist); ` +
      `${rootItem.label.label} | ${rootItem.description} | badge ${api.staleView.badge && api.staleView.badge.value}`);
    // Every entry with somewhere to go can be clicked (a mark whose file is
    // gone has nowhere); one renamed away opens its likely new name.
    for (const e of staleItems) {
      const it = api.staleList.getTreeItem(e);
      const where = !e.orphan || e.orphan.path || e.orphan.renamedTo;
      assert(!where || it.command, `no click for ${it.label.label || it.label}`);
    }
    const orphan = staleItems.find(e => e.orphan && e.orphan.renamedTo);
    if (orphan) {
      await vscode.commands.executeCommand('workbench.action.closeAllEditors');
      const cmd = api.staleList.getTreeItem(orphan).command;
      await vscode.commands.executeCommand(cmd.command, ...cmd.arguments);
      const oe = vscode.window.activeTextEditor;
      log(`click ${orphan.orphan.qname.split('.').pop()} -> ` +
        `${path.relative(folder, oe.document.uri.fsPath)}:${oe.selection.active.line + 1} ` +
        `"${oe.document.lineAt(oe.selection.active.line).text.trim().slice(0, 30)}"`);
      assert(oe.document.lineAt(oe.selection.active.line).text.trim()
        .startsWith(api.data.defs[orphan.orphan.renamedTo].name));
    }
    // Without a reviewed copy (000000000000 has none), only the name.
    const rootDef = api.data.defs[data.root];
    const rootDoc = await vscode.workspace.openTextDocument(path.join(folder, rootDef.path));
    const show = r => `${r.range.start.line + 1}:${r.range.start.character + 1}-` +
      `${r.range.end.character + 1} "${rootDoc.getText(r.range)}"`;
    let ranges = api.staleRanges(rootDoc);
    log(`no copy: ${ranges.changed.map(show).join(', ')}`);
    assert.strictEqual(ranges.changed.length, 1);
    assert.strictEqual(rootDoc.getText(ranges.changed[0].range), rootDef.name);

    // With a reviewed copy: one edited line and one removed line.
    const start = rootDef.line - 1;
    const now = [];
    for (let i = start; i <= rootDef.end - 1; i++) {
      const t = rootDoc.lineAt(i).text;
      if (t.trim() && !t.trim().startsWith('--')) now.push(t);
    }
    const was = [...now];
    was[1] = was[1].replace(/=/, '= reviewedVersion');
    was.splice(2, 0, '  removedSinceReview');
    const snap = path.join(process.env.PROOF_MAP_BUILD || path.join(folder, '_build'),
      'proof-map-reviewed', '000000000000.txt');
    fs.writeFileSync(snap, was.join('\n'));
    try {
      await api.refresh(false);
      ranges = api.staleRanges(rootDoc);
      log(`changed: ${ranges.changed.map(show).join(', ')} | removed before line ` +
        `${ranges.removed.map(r => r.range.start.line + 1).join(', ')}`);
      assert(ranges.changed.length >= 1 && ranges.changed.every(r => r.range.start.line === start + 1));
      assert(ranges.changed.every(r => r.range.end.character - r.range.start.character < 20));
      assert.strictEqual(ranges.removed.length, 1);
    } finally {
      fs.rmSync(snap, { force: true });
    }
    await api.mark([data.root], true);              // reviewed again
    assert.strictEqual(api.data.defs[data.root].status, 'done');
    assert(!api.staleList.getChildren().some(e => e.qn === data.root));
    await api.mark([data.root], false);

    // A whole file: marked, its top CodeLens, then the Undo path. The file is
    // the first with two or more definitions left to review.
    const left = {};
    for (const d of Object.values(api.data.defs)) {
      if (d.status !== 'done' && d.belowRoot) left[d.path] = (left[d.path] || 0) + 1;
    }
    const barFile = Object.keys(left).sort().find(f => left[f] >= 2);
    assert(barFile, 'no file with two definitions left to review');
    const inBar = () => Object.entries(api.data.defs).filter(([, d]) => d.path === barFile);
    const fresh = inBar().filter(([, d]) => d.status !== 'done').map(([k]) => k);
    await api.markFile({ file: barFile });
    assert(inBar().every(([, d]) => d.status === 'done'), 'file not fully marked');
    const barUri = vscode.Uri.file(path.join(folder, barFile));
    const barLenses = await vscode.commands.executeCommand('vscode.executeCodeLensProvider', barUri);
    const topLens = barLenses.find(l => l.range.start.line === 0 && l.command);
    log(`file ${barFile}: ${inBar().length} definitions marked; top lens: ${topLens && topLens.command.title}`);
    assert(topLens && topLens.command.command === 'proofMap.unmarkFile');

    // Explorer decorations: ✓ for the marked file, and VS Code's badge rule
    // (one or two characters) for every file and folder that gets one.
    const deco = u => api.decorations.provideFileDecoration(u);
    const barDeco = deco(barUri);
    log(`explorer: ${path.basename(barFile)} "${barDeco.badge}" ${barDeco.color && barDeco.color.id} | ${barDeco.tooltip}`);
    assert.strictEqual(barDeco.badge, '✓');
    const uris = [...new Set(Object.values(api.data.defs).map(d => d.path))]
      .flatMap(f => [f, path.dirname(f)])
      .map(f => vscode.Uri.file(path.join(folder, f)));
    const decos = uris.map(deco).filter(Boolean);
    assert(decos.every(x => x.badge.length === 1 || x.badge.length === 2), 'badge too long');
    const lib = deco(vscode.Uri.file(path.join(folder, 'LTL/1-Lib')));
    const prelude = deco(vscode.Uri.file(path.join(folder, 'LTL/1-Lib/Prelude.agda')));
    log(`explorer: ${decos.length} decorations; LTL/1-Lib "${lib.badge}" | ${lib.tooltip}; ` +
      `Prelude "${prelude && prelude.badge}" | ${prelude && prelude.tooltip}`);
    assert(prelude && prelude.badge, 'Prelude has no badge');

    // A Prelude definition is reviewable: lenses, a mark, and a tree when focused.
    const preludeUri = vscode.Uri.file(path.join(folder, 'LTL/1-Lib/Prelude.agda'));
    const pLenses = await vscode.commands.executeCommand('vscode.executeCodeLensProvider', preludeUri);
    const sym = Object.keys(api.data.defs).find(k => k.endsWith('.Base.sym'));
    await api.mark([sym], true);
    assert.strictEqual(api.data.defs[sym].status, 'done');
    await api.mark([sym], false);
    log(`Prelude: ${pLenses.filter(l => l.command && l.command.command === 'proofMap.toggleReview').length} ` +
      `definitions with lenses; sym marked and unmarked`);
    await api.mark(fresh, false);
    assert(inBar().every(([k, d]) => fresh.includes(k) ? d.status !== 'done' : true));
    log(`after undo: ${inBar().filter(([, d]) => d.status === 'done').length} marked; ` +
      `explorer badge "${deco(barUri).badge}"`);
    assert.notStrictEqual(deco(barUri).badge, '✓');

    // Unreviewed definitions of a file: the list, the top lens that opens it,
    // and next/previous from the cursor, wrapping around.
    const barDoc = await vscode.workspace.openTextDocument(barUri);
    const barEd = await vscode.window.showTextDocument(barDoc);
    const todo = api.unreviewedIn(barDoc);
    assert(todo.length >= 2, 'too few unreviewed definitions to step through');
    assert(todo.every((u, i) => i === 0 || todo[i - 1].line <= u.line), 'not in file order');
    const openLens = (await vscode.commands.executeCommand('vscode.executeCodeLensProvider', barUri))
      .find(l => l.range.start.line === 0 && l.command);
    assert.strictEqual(openLens.command.command, 'proofMap.listUnreviewed');
    const cursor = () => barEd.selection.active.line;
    barEd.selection = new vscode.Selection(0, 0, 0, 0);
    await vscode.commands.executeCommand('proofMap.nextUnreviewed');
    const first = cursor();
    await vscode.commands.executeCommand('proofMap.nextUnreviewed');
    const second = cursor();
    await vscode.commands.executeCommand('proofMap.previousUnreviewed');
    const back = cursor();
    await vscode.commands.executeCommand('proofMap.previousUnreviewed');
    const wrapped = cursor();
    log(`unreviewed in ${barFile}: ${todo.length}; top lens: ${openLens.command.title}; ` +
      `next ${first + 1}, ${second + 1}; previous ${back + 1}, ${wrapped + 1}`);
    assert.strictEqual(first, todo[0].line);
    assert.strictEqual(second, todo[1].line);
    assert.strictEqual(back, todo[0].line);
    assert.strictEqual(wrapped, todo[todo.length - 1].line);

    // Claude's triage (PROOF_MAP_TRIAGE, set by test/run): the stale view
    // groups by it, shows each summary, and Accept Group re-marks the members
    // whose code is as triaged; one triaged at another digest is left out.
    const triageFile = process.env.PROOF_MAP_TRIAGE;
    if (triageFile) {
      let stale = Object.keys(api.data.defs).filter(k => api.data.defs[k].status === 'stale');
      if (stale.length < 3) {
        const picks = Object.keys(api.data.defs).filter(k => api.data.defs[k].belowRoot).slice(0, 3);
        await api.mark(picks, true);
        fs.writeFileSync(ledger, fs.readFileSync(ledger, 'utf8').split('\n').map(l =>
          picks.some(k => l.startsWith(k + '\t')) ? l.replace(/\t[0-9a-f]{12}\t/, '\t000000000000\t') : l)
          .join('\n'));
        await api.refresh(false);
        stale = picks;
      }
      const [s1, s2, s3] = stale;
      const item = (qn, digest) => ({ qname: qn, digest: digest || api.data.defs[qn].digest, summary: `about ${api.data.defs[qn].name}` });
      fs.writeFileSync(triageFile, JSON.stringify({ created: 'test', groups: [
        { id: 'test-low', title: 'Test group', risk: 'low', why: 'a test',
          items: [item(s1), item(s2), item(s3, '000000000000')] }],
      orphans: [] }));
      await api.refresh(false);
      // Risk levels at the top, then groups; a group opens with its reason.
      const top = api.staleList.getChildren();
      const risk = top.find(e => e.risk);
      const riskItem = api.staleList.getTreeItem(risk);
      const group = api.staleList.getChildren(risk)[0];
      const groupItem = api.staleList.getTreeItem(group);
      const rows = api.staleList.getChildren(group);
      const members = rows.filter(e => e.qn);
      const untriaged = top.find(e => e.untriaged);
      const label = e => { const l = api.staleList.getTreeItem(e).label; return l.label || l; };
      const desc = api.staleList.getTreeItem(members[0]).description;
      log(`triage: ${riskItem.label} (${riskItem.description}) > "${groupItem.label}" ` +
        `${groupItem.description} > ${rows.map(label).join(' | ')}; first "${desc}"; ` +
        `not triaged ${untriaged ? untriaged.untriaged.length : 0}`);
      assert.strictEqual(riskItem.label, 'Low risk');
      assert(rows[0].why, 'the reason comes first');
      assert.strictEqual(members.length, 2);
      assert(desc.startsWith('about '), desc);
      assert(untriaged && untriaged.untriaged.includes(s3));
      // The re-review tab draws every out-of-date review (triaged or not),
      // and the native diff shows the definition as reviewed.
      const within = (promise, ms) => Promise.race([promise, new Promise(r => setTimeout(() => r(null), ms))]);
      let drawn = api.nextRender();
      api.openReview();
      const page = await within(drawn, 30000);
      const total = Object.values(api.data.defs).filter(d => d.status === 'stale').length +
        (api.data.orphans || []).length;
      log(`re-review tab: ${page ? `${page.groups} cards, ${page.rows} rows` : 'did not draw'}; out of date ${total}`);
      assert(page && page.rows === total, 'the tab does not show every out-of-date review');
      await vscode.commands.executeCommand('proofMap.showDiff', s1);
      const tab = vscode.window.tabGroups.activeTabGroup.activeTab;
      assert(tab && tab.input instanceof vscode.TabInputTextDiff, 'no diff editor');
      const left = await vscode.workspace.openTextDocument(tab.input.original);
      const reviewed = api.data.defs[s1].reviewedSource;
      log(`diff: "${tab.label}"; reviewed side ${left.lineCount - 1} lines`);
      assert(!reviewed || left.getText() === reviewed.join('\n') + '\n');
      drawn = api.nextRender();
      await api.acceptGroup(risk);
      const redrawn = await within(drawn, 30000);
      log(`after Accept: the tab shows ${redrawn ? redrawn.rows : '?'} rows`);
      assert(redrawn && redrawn.rows === total - 2);
      api.reviewPanel && api.reviewPanel.dispose();
      const after = [s1, s2, s3].map(k => api.data.defs[k].status);
      log(`after Accept Group: ${after.join(', ')}; groups left ${api.staleList.getChildren().filter(e => e.group).length}`);
      assert.deepStrictEqual(after, ['done', 'done', 'stale']);
      fs.rmSync(triageFile, { force: true });
    } else {
      log('triage: skipped (PROOF_MAP_TRIAGE not set)');
    }
  } catch (e) {
    failed = true;
    log('FAIL ' + (e.stack || e));
  } finally {
    if (before === null) fs.rmSync(ledger, { force: true });
    else fs.writeFileSync(ledger, before);
    log(failed ? 'RESULT: failed' : 'RESULT: passed');
    fs.writeFileSync(process.env.PROOF_MAP_TEST_OUT, out.join('\n') + '\n');
  }
};
