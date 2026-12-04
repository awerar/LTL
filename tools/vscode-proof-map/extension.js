// Proof Map: a VS Code front end to tools/proof-map.
//
// All analysis stays in the Python script; this extension runs
// `tools/proof-map json` and shows the result as a tree under the root (or,
// in users mode, the definitions that use a given one), lists of what to
// review next top down and bottom up, a status bar summary and CodeLenses in
// Agda files, and the out-of-date reviews as Claude triaged them, in a view
// and in a Re-review tab (a webview, media/review.js). Ticking a checkbox runs `proof-map done` or `undo`. Saving an Agda
// file re-runs Agda; ledger changes only re-read the last generated HTML
// (--cached). Calls to the script run one at a time.

const vscode = require('vscode');
const cp = require('child_process');
const path = require('path');
const fs = require('fs');

const SEP = '\u0000';

let output;
let data = null;            // the parsed JSON, or null before the first run
let folder = null;          // the workspace folder holding tools/proof-map

// ---------------------------------------------------------------------------
// Running the script

let queue = Promise.resolve();

// `start`, if given, runs when the job's turn comes, just before the script.
function run(args, start) {
  const config = vscode.workspace.getConfiguration('proofMap');
  const script = path.resolve(folder, config.get('command'));
  const job = queue.then(() => new Promise((resolve, reject) => {
    if (start) start();
    cp.execFile(script, args, { cwd: folder, maxBuffer: 64 << 20 },
      (err, stdout, stderr) => {
        if (stderr.trim()) output.appendLine(stderr.trim());
        if (err) reject(new Error(stderr.trim() || err.message));
        else resolve(stdout);
      });
  }));
  queue = job.catch(() => {});
  return job;
}

// Coalesces refreshes: a full run (Agda) wins over a cached one.
let pending = null;
let pendingFull = false;
let listeners = [];

function refresh(full) {
  pendingFull = pendingFull || full;
  if (pending) return pending;
  pending = new Promise(resolve => setTimeout(resolve, 300)).then(async () => {
    const args = pendingFull ? [] : ['--cached'];
    pending = null;
    pendingFull = false;
    try {
      data = JSON.parse(await run([...args, 'json', currentRoot()],
        () => { seenLedger = readLedger(); }));
      if (data.agdaError) {
        output.appendLine('Agda failed; showing the last checked state.');
      }
    } catch (e) {
      output.appendLine(String(e.message || e));
      vscode.window.showErrorMessage(`Proof Map: ${firstLine(e.message)}`,
        'Show Output').then(c => c && output.show());
    }
    listeners.forEach(f => f());
  });
  return pending;
}

function firstLine(s) {
  return String(s || '').split('\n').find(l => l.trim()) || 'failed';
}

// Marking a renamed definition also re-marks the users whose only change
// is the rename; the script says so on a line starting with ↻.
function reportRenames(out) {
  const line = String(out).split('\n').find(l => l.startsWith('↻'));
  if (line) vscode.window.showInformationMessage(`Proof Map: ${line.slice(1).trim()}`);
}

// The ledger, and its text as the last map was read with: a change to it
// that the map already shows (the extension's own marks) needs no refresh.
function ledgerPath() {
  return process.env.PROOF_MAP_LEDGER || path.join(folder, 'docs', 'review.tsv');
}
function readLedger() {
  try { return fs.readFileSync(ledgerPath(), 'utf8'); } catch (e) { return null; }
}
let seenLedger;

async function mark(qnames, done, note) {
  if (!qnames.length) return;
  // Show the new state at once; the script's answer follows.
  if (data) {
    const today = new Date().toISOString().slice(0, 10);
    for (const qn of qnames) {
      const d = def(qn);
      if (!d) continue;
      d.status = done ? 'done' : 'open';
      d.reviewed = done ? { date: today, note: note || (d.reviewed && d.reviewed.note) || '' } : null;
    }
    listeners.forEach(f => f());
  }
  const args = ['--cached', done ? 'done' : 'undo', ...qnames];
  if (done && note) args.push('-m', note);
  try {
    reportRenames(await run(args));
  } catch (e) {
    vscode.window.showErrorMessage(`Proof Map: ${firstLine(e.message)}`);
  }
  await refresh(false);
}

// ---------------------------------------------------------------------------
// State

let state;                  // context.workspaceState

function currentRoot() {
  return state.get('root') ||
    vscode.workspace.getConfiguration('proofMap').get('root');
}

function openOnly() {
  return state.get('openOnly', false);
}

// In users mode the tree shows who uses this definition, upwards.
function usersOf() {
  const qn = state.get('usersOf');
  return qn && def(qn) ? qn : null;
}

function def(qn) {
  return data && data.defs[qn];
}

function stripLine(name) {
  return name.replace(/@\d+$/, '');
}

// The line (0-based) of a definition in an open document. The stored line
// comes from the last successful Agda run, so if the text there does not
// start the definition, the nearest line that does is used.
function locate(doc, d) {
  const name = stripLine(d.name);
  // A module application is named `open M` after the module it applies.
  const applied = name.startsWith('open ') && name.slice(5);
  const starts = i => {
    const t = doc.lineAt(i).text.trimStart()
      .replace(/^(data|record|pattern)\s+/, '');
    if (applied) {
      return /^(open|module)\s/.test(t) &&
        new RegExp(`(^|[\\s.])${applied.replace(/\W/g, '\\$&')}(\\s|$)`).test(t);
    }
    return t.startsWith(name) &&
      (t.length === name.length || /[\s:]/.test(t[name.length]));
  };
  const want = Math.min(Math.max(d.line - 1, 0), doc.lineCount - 1);
  if (starts(want)) return want;
  for (let k = 1; k < doc.lineCount; k++) {
    if (want - k >= 0 && starts(want - k)) return want - k;
    if (want + k < doc.lineCount && starts(want + k)) return want + k;
  }
  return want;
}

async function openDef(qn) {
  const d = def(qn);
  if (!d) return;
  const doc = await vscode.workspace.openTextDocument(
    vscode.Uri.file(path.join(folder, d.path)));
  const line = locate(doc, d);
  const range = new vscode.Range(line, 0, line, 0);
  await vscode.window.showTextDocument(doc,
    { selection: range, preview: true });
}

// ---------------------------------------------------------------------------
// Tree items

const ICON = {
  stale: new vscode.ThemeIcon('warning',
    new vscode.ThemeColor('list.warningForeground')),
  complete: new vscode.ThemeIcon('pass-filled',
    new vscode.ThemeColor('testing.iconPassed')),
};

function moduleShort(d) {
  return d.module.replace(/^LTL\./, '');
}

function tooltip(d) {
  const md = new vscode.MarkdownString();
  md.appendMarkdown(`**${d.name}**  \n\`${d.path}:${d.line}\`\n\n`);
  if (d.status === 'done') {
    md.appendMarkdown(`Reviewed ${d.reviewed.date}`);
  } else if (d.status === 'stale') {
    md.appendMarkdown(`Changed since its review on ${d.reviewed.date}`);
  } else {
    md.appendMarkdown('Not reviewed');
  }
  if (d.reviewed && d.reviewed.note) md.appendText(`: ${d.reviewed.note}`);
  md.appendMarkdown(`\n\n${d.open} open below, uses ${d.uses.length}, ` +
    `used by ${d.usedBy.length}`);
  if (d.library.length) md.appendText(`\nlibrary: ${d.library.join(' ')}`);
  return md;
}

function treeItem(el, description) {
  const d = def(el.qn);
  const recursive = el.path.indexOf(el.qn) < el.path.length - 1;
  const kids = !el.flat && !recursive && children(el).length > 0;
  // A stale definition's name is highlighted and its description says so.
  const label = d.status === 'stale'
    ? { label: d.name, highlights: [[0, d.name.length]] } : d.name;
  const item = new vscode.TreeItem(label,
    !kids ? vscode.TreeItemCollapsibleState.None
      : el.path.length === 1 ? vscode.TreeItemCollapsibleState.Expanded
        : vscode.TreeItemCollapsibleState.Collapsed);
  item.id = (el.flat ? 'next-' + el.flat : 'tree') + SEP + el.path.join(SEP);
  item.description = (d.status === 'stale' ? 'changed since review · ' : '') +
    (description !== undefined ? description
    : (recursive ? '↻ ' : '') +
      (!usersOf() && d.open && d.uses.length ? `${d.open} open · ` : '') +
      moduleShort(d));
  item.tooltip = tooltip(d);
  item.checkboxState = d.status === 'done'
    ? vscode.TreeItemCheckboxState.Checked
    : vscode.TreeItemCheckboxState.Unchecked;
  if (d.status === 'stale') item.iconPath = ICON.stale;
  else if (d.open === 0 && d.uses.length) item.iconPath = ICON.complete;
  item.contextValue = 'def';
  item.command = { command: 'proofMap.open', title: 'Open', arguments: [el.qn] };
  return item;
}

function children(el) {
  const d = def(el.qn);
  if (!d || el.path.indexOf(el.qn) < el.path.length - 1) return [];
  if (usersOf()) return d.usedBy.filter(def);
  return d.uses.filter(c => {
    const e = def(c);
    return e && !(openOnly() && e.status === 'done' && e.open === 0);
  });
}

function treeRoot() {
  return usersOf() || data.root;
}

class TreeProvider {
  constructor() {
    this.emitter = new vscode.EventEmitter();
    this.onDidChangeTreeData = this.emitter.event;
  }
  getTreeItem(el) { return treeItem(el); }
  getChildren(el) {
    if (!data) return [];
    if (!el) return def(treeRoot()) ? [{ qn: treeRoot(), path: [treeRoot()] }] : [];
    return children(el).map(c => ({ qn: c, path: [...el.path, c] }));
  }
  getParent(el) {
    if (el.path.length < 2) return undefined;
    const p = el.path.slice(0, -1);
    return { qn: p[p.length - 1], path: p };
  }
  // The shortest path from the root to qn through visible children.
  pathTo(qn) {
    if (!data) return null;
    const prev = new Map([[treeRoot(), null]]);
    const todo = [treeRoot()];
    while (todo.length) {
      const k = todo.shift();
      if (k === qn) {
        const p = [];
        for (let x = k; x !== null; x = prev.get(x)) p.unshift(x);
        return { qn, path: p };
      }
      for (const c of children({ qn: k, path: [k] })) {
        if (!prev.has(c)) { prev.set(c, k); todo.push(c); }
      }
    }
    return null;
  }
}

// The definitions to review next: top down, those with a reviewed user;
// bottom up, those whose uses are all reviewed. The script groups them by
// branch (the children of the root, heaviest first) and orders each branch
// so that a subtree is finished before the next. A branch is shown as its
// own item, holding the rest of its group; the first one starts expanded.
class NextProvider {
  constructor(up) {
    this.up = up;
    this.dir = up ? 'up' : 'down';
    this.emitter = new vscode.EventEmitter();
    this.onDidChangeTreeData = this.emitter.event;
  }
  getTreeItem(el) {
    const d = def(el.qn);
    let desc;
    if (this.up) {
      desc = `${d.above} above · ` + (d.uses.length
        ? `uses ${d.uses.length}, all reviewed · ${moduleShort(d)}` : moduleShort(d));
    } else {
      const by = d.usedBy.filter(u => def(u) && def(u).status === 'done')
        .map(u => def(u).name);
      desc = `${d.open} open below · ` +
        (by.length ? `used by ${by.join(', ')}` : moduleShort(d));
    }
    if (el.group) desc = `${el.group.length} next · ${d.open} open below`;
    const item = treeItem(el, desc);
    if (el.group && el.group.length) {
      item.collapsibleState = el.first
        ? vscode.TreeItemCollapsibleState.Expanded
        : vscode.TreeItemCollapsibleState.Collapsed;
    }
    return item;
  }
  getChildren(el) {
    if (!data) return [];
    if (el) {
      return (el.group || []).map(qn => ({ qn, path: [el.qn, qn], flat: this.dir }));
    }
    const groups = data.branches
      .map(b => ({ branch: b.branch, items: b[this.dir].filter(def) }))
      .filter(b => b.items.length && def(b.branch));
    return groups.map((b, i) => {
      const rest = b.items.filter(qn => qn !== b.branch);
      return rest.length
        ? { qn: b.branch, path: [b.branch], flat: this.dir, group: rest, first: i === 0 }
        : { qn: b.branch, path: [b.branch], flat: this.dir };
    });
  }
}

// ---------------------------------------------------------------------------
// Explorer decorations: per Agda file (and folder), a badge with the number
// of open definitions, ✓ when all are reviewed (green) and ~ when some
// changed since their review (yellow). Partly reviewed files get no colour,
// so git's colours still show. Untracked modules (builtins, Statement, Main) get
// nothing.

class Decorations {
  constructor() {
    this.emitter = new vscode.EventEmitter();
    this.onDidChangeFileDecorations = this.emitter.event;
  }
  provideFileDecoration(uri) {
    if (!data || uri.scheme !== 'file' ||
        !vscode.workspace.getConfiguration('proofMap').get('explorerBadges')) {
      return undefined;
    }
    const rel = path.relative(folder, uri.fsPath).split(path.sep).join('/');
    if (!rel || rel.startsWith('..')) return undefined;
    const isFile = rel.endsWith('.agda');
    const defs = Object.values(data.defs)
      .filter(d => isFile ? d.path === rel : d.path.startsWith(rel + '/'));
    if (!defs.length) return undefined;
    const done = defs.filter(d => d.status === 'done').length;
    const stale = defs.filter(d => d.status === 'stale').length;
    const open = defs.length - done;
    const where = isFile ? '' : ' in this folder';
    const tooltip = `Proof Map: ${done === defs.length ? `all ${defs.length}` : `${done}/${defs.length}`}` +
      ` reviewed${where}` + (stale ? ` · ${stale} changed since review` : '');
    if (stale) {
      return new vscode.FileDecoration('~', tooltip,
        new vscode.ThemeColor('list.warningForeground'));
    }
    if (!open) {
      return new vscode.FileDecoration('✓', tooltip,
        new vscode.ThemeColor('testing.iconPassed'));
    }
    return new vscode.FileDecoration(open > 99 ? '9+' : String(open), tooltip);
  }
}

// ---------------------------------------------------------------------------
// Out-of-date reviews: definitions changed since their review, and marks
// whose definition no longer exists (renamed or removed). They get their own
// view (shown only when there are some), a highlight in the editor and a
// warning in the status bar.

// Claude's triage of the stale reviews (written by /rereview): groups by
// cause and risk, each member with a one-line summary. Members are stale
// definitions, or marks whose definition is gone (`orphan`, with where it
// went). The script keeps only members whose code is as triaged.
function triageOf(qn) {
  if (!data || !data.triage) return null;
  for (const group of data.triage.groups) {
    const it = group.items.find(i => i.qname === qn);
    if (it) return { group, summary: it.summary };
  }
  return null;
}

const RISK_ICON = {
  low: new vscode.ThemeIcon('pass', new vscode.ThemeColor('testing.iconPassed')),
  medium: new vscode.ThemeIcon('warning', new vscode.ThemeColor('list.warningForeground')),
  high: new vscode.ThemeIcon('error', new vscode.ThemeColor('list.errorForeground')),
};

function staleDefs() {
  if (!data) return [];
  return Object.entries(data.defs).filter(([, d]) => d.status === 'stale')
    .sort(([, a], [, b]) => a.path.localeCompare(b.path) || a.line - b.line)
    .map(([k]) => k);
}

const RISK_TEXT = {
  low: 'statements unchanged, or only renamed or reordered',
  medium: 'statements changed in a way that should be equivalent',
  high: 'the meaning may have changed: check each one',
};

// A name as the tree shows it: the module's last part, for a mark that
// moved between files.
const lastPart = m => m.split('.').pop();

class StaleProvider {
  constructor() {
    this.emitter = new vscode.EventEmitter();
    this.onDidChangeTreeData = this.emitter.event;
  }
  getTreeItem(el) {
    if (el.risk) {
      const n = el.groups.reduce((k, g) => k + g.items.length, 0);
      const item = new vscode.TreeItem(
        `${el.risk[0].toUpperCase()}${el.risk.slice(1)} risk`,
        vscode.TreeItemCollapsibleState.Expanded);
      item.id = 'risk' + SEP + el.risk;
      item.description = `${n} in ${el.groups.length} group${el.groups.length > 1 ? 's' : ''}`;
      item.tooltip = `${RISK_TEXT[el.risk] || ''}. Accept to re-mark all ${n}.`;
      item.iconPath = RISK_ICON[el.risk] || ICON.stale;
      item.contextValue = 'triageGroup';
      return item;
    }
    if (el.group) {
      const g = el.group;
      const item = new vscode.TreeItem(g.title, vscode.TreeItemCollapsibleState.Collapsed);
      item.id = 'group' + SEP + g.id;
      item.description = String(g.items.length);
      item.tooltip = new vscode.MarkdownString(`${g.why}\n\n*Accept Group* re-marks all ${g.items.length}.`);
      item.contextValue = 'triageGroup';
      return item;
    }
    if (el.why) {
      const item = new vscode.TreeItem(el.why.why);
      item.id = 'why' + SEP + el.why.id;
      item.tooltip = el.why.why;
      item.iconPath = new vscode.ThemeIcon('info');
      return item;
    }
    if (el.untriaged) {
      const item = new vscode.TreeItem('Not triaged', vscode.TreeItemCollapsibleState.Collapsed);
      item.id = 'untriaged';
      item.description = String(el.untriaged.length);
      item.tooltip = 'Changed since the triage, or not in it: run /rereview in Claude Code again.';
      item.iconPath = new vscode.ThemeIcon('circle-large-outline');
      return item;
    }
    if (el.orphan) return orphanItem(el.orphan);
    const d = def(el.qn);
    const t = triageOf(el.qn);
    const item = treeItem(el, t ? t.summary : `reviewed ${d.reviewed.date} · ${moduleShort(d)}`);
    if (t) {
      // In a group every item is out of date, so no warning: the name, what
      // changed, and where.
      item.label = d.name;
      item.description = `${t.summary} · ${lastPart(d.module)}`;
      item.iconPath = new vscode.ThemeIcon('diff');
      item.tooltip.appendMarkdown(`\n\n**Claude**: ${t.summary}`);
    }
    return item;
  }
  // With a triage: risk levels, their groups, then each group's reason, its
  // old marks (where they went) and its changed definitions. Without: one
  // list.
  getChildren(el) {
    if (!data) return [];
    const item = qn => ({ qn, path: [qn], flat: 'stale' });
    const orphan = qn => {
      const o = (data.orphans || []).find(x => x.qname === qn);
      return o && { orphan: o };
    };
    const where = qn => { const d = def(qn); return d ? [d.path, d.line] : ['', 0]; };
    const byPlace = (a, b) => {
      const [pa, la] = where(a), [pb, lb] = where(b);
      return pa.localeCompare(pb) || la - lb;
    };
    if (el && el.risk) return el.groups.map(group => ({ group }));
    if (el && el.group) {
      const moved = el.group.items.filter(i => i.orphan).map(i => orphan(i.qname)).filter(Boolean);
      const changed = el.group.items.filter(i => !i.orphan && def(i.qname))
        .map(i => i.qname).sort(byPlace).map(item);
      return [{ why: el.group }, ...moved, ...changed];
    }
    if (el && el.untriaged) return el.untriaged.map(item);
    if (el) return [];
    const orphans = (data.orphans || []).filter(o => !triageOf(o.qname))
      .map(o => ({ orphan: o }));
    if (!data.triage || !data.triage.groups.length) {
      return [...staleDefs().map(item), ...orphans];
    }
    const rest = staleDefs().filter(qn => !triageOf(qn));
    const risks = ['low', 'medium', 'high', undefined].map(risk => ({
      risk: risk || 'unrated', groups: data.triage.groups.filter(g => (g.risk || undefined) === risk) }))
      .filter(r => r.groups.length);
    return [...risks, ...(rest.length ? [{ untriaged: rest }] : []), ...orphans];
  }
}

// A mark whose definition no longer exists. In a triage group it reads as
// where it went (`All → Inside`, `Pred` removed); clicking opens the new
// name, or else the file its module was in.
function orphanItem(o) {
  const to = o.renamedTo && def(o.renamedTo);
  const t = triageOf(o.qname);
  const parts = o.qname.split('.');
  const oldName = parts.pop();
  const oldModule = parts.pop();
  let label = o.qname.replace(/^LTL\./, '');
  let description = (to ? `renamed to ${to.name}` : 'no longer exists') + ` · reviewed ${o.date}`;
  if (t) {
    label = !to ? `${oldName} (removed)` : to.name === oldName ? oldName : `${oldName} → ${to.name}`;
    const moved = to && lastPart(to.module) !== oldModule ? `${oldModule} → ${lastPart(to.module)}`
      : lastPart(to ? to.module : oldModule);
    description = `${t.summary.replace(/^removed\W*/i, '')} · ${moved}`;
  }
  const item = new vscode.TreeItem(label);
  item.id = 'orphan' + SEP + o.qname;
  item.description = description;
  item.tooltip = (to
    ? `${o.qname} is now ${to.name} (${to.path}:${to.line})` +
      (o.byTriage ? ', as Claude judged. ' : ', with the same code. ') +
      `Marking ${to.name} reviewed removes the old mark.`
    : t ? `${o.qname} was removed since its review, as Claude judged.`
      : `${o.qname}: renamed or removed since its review; /rereview in Claude Code can tell which.`) +
    ' Right-click to remove the mark.' + (t ? `\n\nClaude: ${t.summary}` : '');
  item.iconPath = t ? new vscode.ThemeIcon(to ? 'arrow-right' : 'trash')
    : new vscode.ThemeIcon('question', new vscode.ThemeColor('list.warningForeground'));
  item.contextValue = 'orphan';
  if (to) {
    item.command = { command: 'proofMap.open', title: 'Open', arguments: [o.renamedTo] };
  } else if (o.path) {
    item.command = { command: 'vscode.open', title: 'Open',
      arguments: [vscode.Uri.file(path.join(folder, o.path))] };
  }
  return item;
}

// The editor shows what changed since the review, not the whole definition:
// changed text on a yellow background, a dashed line where lines were
// removed, each with the reviewed text on hover. Without a reviewed copy to
// compare with, only the definition's name is marked.
const ruler = {
  overviewRulerColor: new vscode.ThemeColor('editorOverviewRuler.warningForeground'),
  overviewRulerLane: vscode.OverviewRulerLane.Left,
};
const staleChanged = vscode.window.createTextEditorDecorationType({
  backgroundColor: new vscode.ThemeColor('proofMap.staleBackground'),
  ...ruler,
});
const staleRemoved = vscode.window.createTextEditorDecorationType({
  isWholeLine: true,
  borderWidth: '1px 0 0 0',
  borderStyle: 'dashed',
  borderColor: new vscode.ThemeColor('list.warningForeground'),
  ...ruler,
});

function hover(d, was) {
  const md = new vscode.MarkdownString(
    `**Proof Map**: changed since its review on ${d.reviewed.date}`);
  const t = d.qname && triageOf(d.qname);
  if (t) {
    md.appendMarkdown(`\n\n**Claude** (${t.group.risk} risk, ${t.group.title}): `);
    md.appendText(t.summary);
  }
  if (was && was.length) {
    md.appendMarkdown('\n\nReviewed:');
    md.appendCodeblock(was.join('\n'), 'agda');
  }
  return md;
}

// The decorations for the stale definitions in a document.
function staleRanges(doc) {
  const changed = [], removed = [];
  if (!data) return { changed, removed };
  const rel = path.relative(folder, doc.uri.fsPath).split(path.sep).join('/');
  const clampLine = n => Math.min(Math.max(n, 0), doc.lineCount - 1);
  for (const d of staleDefs().map(qn => ({ ...def(qn), qname: qn })).filter(e => e.path === rel)) {
    const start = locate(doc, d);
    if (!d.changes) {
      const name = d.name.replace(/@\d+$/, '');
      const text = doc.lineAt(start).text;
      const at = Math.max(text.indexOf(name), 0);
      changed.push({ range: new vscode.Range(start, at, start, at + name.length),
        hoverMessage: hover(d).appendMarkdown('\n\n(no reviewed copy to compare with)') });
      continue;
    }
    for (const c of d.changes.lines) {
      const line = clampLine(start + c.line);
      const text = doc.lineAt(line).text;
      const spans = c.spans ||
        [[text.length - text.trimStart().length, text.length]];
      for (const [a, b] of spans) {
        changed.push({
          range: new vscode.Range(line, Math.min(a, text.length), line, Math.min(b, text.length)),
          hoverMessage: hover(d, c.old === null ? [] : [c.old]),
        });
      }
    }
    for (const r of d.changes.removed) {
      const line = clampLine(start + r.line);
      removed.push({ range: new vscode.Range(line, 0, line, 0), hoverMessage: hover(d, r.old) });
    }
  }
  return { changed, removed };
}

// The definitions of a document that are not reviewed (open, or changed
// since their review), in the order they appear, each with its line.
function unreviewedIn(doc) {
  if (!data) return [];
  const rel = path.relative(folder, doc.uri.fsPath).split(path.sep).join('/');
  return Object.entries(data.defs)
    .filter(([, d]) => d.path === rel && d.status !== 'done')
    .map(([qn, d]) => ({ qn, d, line: locate(doc, d) }))
    .sort((a, b) => a.line - b.line);
}

// Open definitions get a mark in the scrollbar; stale ones already have
// theirs from the changed lines.
const openRuler = vscode.window.createTextEditorDecorationType({
  overviewRulerColor: new vscode.ThemeColor('editorOverviewRuler.infoForeground'),
  overviewRulerLane: vscode.OverviewRulerLane.Left,
});

function highlightStale() {
  for (const ed of vscode.window.visibleTextEditors) {
    if (ed.document.uri.fsPath.endsWith('.agda')) {
      const { changed, removed } = staleRanges(ed.document);
      ed.setDecorations(staleChanged, changed);
      ed.setDecorations(staleRemoved, removed);
      ed.setDecorations(openRuler, unreviewedIn(ed.document)
        .filter(u => u.d.status === 'open')
        .map(u => new vscode.Range(u.line, 0, u.line, 0)));
    }
  }
}

// The path from the configured root down to the focused branch, by names.
function breadcrumb() {
  if (!data || !state.get('root')) return null;
  const want = vscode.workspace.getConfiguration('proofMap').get('root');
  const top = Object.keys(data.defs).find(k => {
    const d = data.defs[k];
    return d.name === want || k === want || k.endsWith('.' + want);
  });
  if (!top || top === data.root) return null;
  const prev = new Map([[data.root, null]]);
  const todo = [data.root];
  while (todo.length) {
    const k = todo.shift();
    if (k === top) {
      const names = [];
      for (let x = k; x !== null; x = prev.get(x)) names.push(def(x).name);
      return names.join(' › ');
    }
    for (const u of def(k).usedBy) {
      if (def(u) && !prev.has(u)) { prev.set(u, k); todo.push(u); }
    }
  }
  return null;
}

// ---------------------------------------------------------------------------
// Re-review: the tab, and diffs against the reviewed version

// Both versions of an out-of-date review: a stale definition as reviewed and
// now, or a vanished definition as reviewed and the one it was renamed to.
function versions(qn) {
  const d = def(qn);
  if (d && d.status === 'stale') {
    return { name: d.name, reviewed: d.reviewedSource, current: d.source };
  }
  const o = data && (data.orphans || []).find(x => x.qname === qn);
  if (o) {
    return { name: o.qname.split('.').pop(), reviewed: o.reviewedSource, current: o.source || [] };
  }
  return null;
}

// Read-only documents holding one side of a diff: proofmap-reviewed and
// proofmap-now, the qualified name in the query.
class VersionDocs {
  constructor() {
    this.emitter = new vscode.EventEmitter();
    this.onDidChange = this.emitter.event;
  }
  provideTextDocumentContent(uri) {
    const v = versions(uri.query);
    if (!v) return '-- no longer out of date';
    const lines = uri.scheme === 'proofmap-reviewed' ? v.reviewed : v.current;
    return lines ? lines.join('\n') + '\n' : '-- no reviewed copy to compare with\n';
  }
}

async function showDiff(qn) {
  const v = versions(qn);
  if (!v) {
    vscode.window.showInformationMessage('Proof Map: that review is not out of date.');
    return;
  }
  const uri = scheme => vscode.Uri.from({ scheme, path: `/${v.name}.agda`, query: qn });
  await vscode.commands.executeCommand('vscode.diff',
    uri('proofmap-reviewed'), uri('proofmap-now'), `${v.name}: as reviewed ↔ now`);
}

// What the tab shows: risk levels with Claude's groups, each item with both
// versions, then what the triage does not cover.
function reviewModel() {
  if (!data) return null;
  const t = data.triage;
  const orphans = new Map((data.orphans || []).map(o => [o.qname, o]));
  const changed = (qn, summary) => {
    const d = def(qn);
    return d && { kind: 'changed', qname: qn, label: d.name, summary: summary || `reviewed ${d.reviewed.date}`,
      module: lastPart(d.module), where: `${d.path}:${d.line}`, path: d.path, line: d.line,
      reviewed: d.reviewedSource, current: d.source };
  };
  const moved = (o, summary) => {
    const to = o.renamedTo && def(o.renamedTo);
    const parts = o.qname.split('.');
    const oldName = parts.pop(), oldModule = parts.pop();
    return { kind: to ? 'moved' : 'removed', qname: o.qname,
      label: !to ? oldName : to.name === oldName ? oldName : `${oldName} → ${to.name}`,
      summary: summary ? summary.replace(/^removed\W*/i, '')
        : to ? 'renamed, with the same code' : `no longer exists (reviewed ${o.date})`,
      module: to && lastPart(to.module) !== oldModule ? `${oldModule} → ${lastPart(to.module)}`
        : lastPart(to ? to.module : oldModule),
      where: to ? `${to.path}:${to.line}` : o.qname,
      reviewed: o.reviewedSource, current: o.source };
  };
  const byPlace = (a, b) => a.path.localeCompare(b.path) || a.line - b.line;
  const groups = (t ? t.groups : []).map(g => ({ id: g.id, title: g.title, why: g.why,
    risk: g.risk || 'unrated',
    items: [
      ...g.items.filter(i => i.orphan && orphans.has(i.qname)).map(i => moved(orphans.get(i.qname), i.summary)),
      ...g.items.filter(i => !i.orphan).map(i => changed(i.qname, i.summary)).filter(Boolean).sort(byPlace),
    ] })).filter(g => g.items.length);
  const risks = ['low', 'medium', 'high', 'unrated'].map(risk => ({
    risk, label: risk === 'unrated' ? 'Unrated' : `${risk[0].toUpperCase()}${risk.slice(1)} risk`,
    text: RISK_TEXT[risk] ? `${RISK_TEXT[risk][0].toUpperCase()}${RISK_TEXT[risk].slice(1)}.` : '',
    groups: groups.filter(g => g.risk === risk) })).filter(r => r.groups.length);
  const triaged = new Set(groups.flatMap(g => g.items.map(i => i.qname)));
  const untriaged = [
    ...staleDefs().filter(qn => !triaged.has(qn)).map(qn => changed(qn)),
    ...(data.orphans || []).filter(o => !triaged.has(o.qname)).map(o => moved(o)),
  ];
  return { triage: !!t, created: t && t.created, risks, untriaged,
    total: staleDefs().length + (data.orphans || []).length };
}

// ---------------------------------------------------------------------------
// CodeLenses

class Lenses {
  constructor() {
    this.emitter = new vscode.EventEmitter();
    this.onDidChangeCodeLenses = this.emitter.event;
  }
  provideCodeLenses(doc) {
    if (!data || !vscode.workspace.getConfiguration('proofMap').get('codeLens')) {
      return [];
    }
    const rel = path.relative(folder, doc.uri.fsPath).split(path.sep).join('/');
    const lenses = [];
    // At the top of the file: how much of it is reviewed (click to list what
    // is not), and a way to mark (or, once complete, unmark) all of it.
    const inFile = Object.values(data.defs).filter(d => d.path === rel);
    if (inFile.length) {
      const done = inFile.filter(d => d.status === 'done').length;
      const top = new vscode.Range(0, 0, 0, 0);
      if (done < inFile.length) {
        lenses.push(new vscode.CodeLens(top, {
          title: `$(checklist) ${done}/${inFile.length} reviewed in this file`,
          tooltip: 'List the unreviewed definitions of this file',
          command: 'proofMap.listUnreviewed', arguments: [{ file: rel }] }));
        lenses.push(new vscode.CodeLens(top, {
          title: 'mark all', command: 'proofMap.markFile', arguments: [{ file: rel }] }));
      } else {
        lenses.push(new vscode.CodeLens(top, {
          title: `$(pass-filled) all ${inFile.length} reviewed in this file`,
          tooltip: 'Remove the marks of this file', command: 'proofMap.unmarkFile',
          arguments: [{ file: rel }] }));
      }
    }
    for (const [qn, d] of Object.entries(data.defs)) {
      if (d.path !== rel) continue;
      const range = new vscode.Range(locate(doc, d), 0, locate(doc, d), 0);
      const title = d.status === 'done' ? `$(pass) reviewed ${d.reviewed.date}`
        : d.status === 'stale'
          ? `$(warning) changed since its review on ${d.reviewed.date} · mark reviewed again`
          : '$(circle-large-outline) not reviewed';
      lenses.push(new vscode.CodeLens(range,
        { title, command: 'proofMap.toggleReview', arguments: [qn] }));
      if (d.status === 'stale') {
        lenses.push(new vscode.CodeLens(range, { title: 'diff',
          tooltip: 'Compare with the version reviewed', command: 'proofMap.showDiff', arguments: [qn] }));
      }
      const below = d.open && d.uses.length ? ` · ${d.open} open below` : '';
      const where = d.belowRoot ? '' : ' · not under the root';
      lenses.push(new vscode.CodeLens(range, {
        title: `uses ${d.uses.length}${below}${where}`,
        tooltip: 'Reveal in the tree',
        command: 'proofMap.reveal', arguments: [qn],
      }));
      lenses.push(new vscode.CodeLens(range, {
        title: `used by ${d.usedBy.length}`,
        tooltip: 'Show the definitions that use this one',
        command: 'proofMap.showUsers', arguments: [qn],
      }));
    }
    return lenses;
  }
}

// ---------------------------------------------------------------------------
// Activation

function activate(context) {
  folder = (vscode.workspace.workspaceFolders || [])
    .map(f => f.uri.fsPath)
    .find(f => fs.existsSync(path.join(f, 'tools', 'proof-map')));
  if (!folder) return;
  state = context.workspaceState;
  output = vscode.window.createOutputChannel('Proof Map');

  const tree = new TreeProvider();
  const versionDocs = new VersionDocs();
  const next = new NextProvider(false);
  const nextUp = new NextProvider(true);
  const lenses = new Lenses();
  const decorations = new Decorations();
  const staleList = new StaleProvider();
  const treeView = vscode.window.createTreeView('proofMap.tree',
    { treeDataProvider: tree, manageCheckboxStateManually: true, showCollapseAll: true });
  const nextView = vscode.window.createTreeView('proofMap.next',
    { treeDataProvider: next, manageCheckboxStateManually: true });
  const staleView = vscode.window.createTreeView('proofMap.stale',
    { treeDataProvider: staleList, manageCheckboxStateManually: true });
  const nextUpView = vscode.window.createTreeView('proofMap.nextUp',
    { treeDataProvider: nextUp, manageCheckboxStateManually: true });
  const status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 50);
  status.command = 'proofMap.tree.focus';
  // Beside the count while focused: a button that unfocuses.
  const unfocusItem = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 49);
  unfocusItem.text = '$(close)';
  unfocusItem.command = 'proofMap.unfocus';

  const setContext = () => {
    vscode.commands.executeCommand('setContext', 'proofMap.openOnly', openOnly());
    vscode.commands.executeCommand('setContext', 'proofMap.customRoot',
      !!state.get('root') || !!state.get('usersOf'));
    vscode.commands.executeCommand('setContext', 'proofMap.focused', !!state.get('root'));
    vscode.commands.executeCommand('setContext', 'proofMap.usersMode', !!state.get('usersOf'));
  };
  setContext();

  listeners.push(() => {
    postModel();
    for (const doc of vscode.workspace.textDocuments) {
      if (doc.uri.scheme.startsWith('proofmap-')) versionDocs.emitter.fire(doc.uri);
    }
    tree.emitter.fire();
    next.emitter.fire();
    nextUp.emitter.fire();
    lenses.emitter.fire();
    decorations.emitter.fire(undefined);
    staleList.emitter.fire();
    highlightStale();
    if (!data) return;
    const outdated = staleDefs().length + (data.orphans || []).length;
    vscode.commands.executeCommand('setContext', 'proofMap.hasStale', outdated > 0);
    staleView.badge = outdated
      ? { value: outdated, tooltip: `${outdated} reviews out of date` } : undefined;
    const below = Object.values(data.defs).filter(d => d.belowRoot);
    const done = below.filter(d => d.status === 'done').length;
    const focus = state.get('root') && def(data.root) ? def(data.root).name : null;
    status.text = `${data.agdaError ? '$(warning)' : '$(checklist)'} ` +
      `${done}/${below.length} reviewed${focus ? ` in ${focus}` : ''}` +
      `${outdated ? ` · $(warning) ${outdated} out of date` : ''}`;
    status.backgroundColor = outdated
      ? new vscode.ThemeColor('statusBarItem.warningBackground') : undefined;
    for (const v of [treeView, nextView, nextUpView]) {
      v.description = focus ? `focus: ${focus}` : undefined;
    }
    // Out-of-date reviews come first; while focused, the status bar takes
    // you to the focused definition.
    status.command = outdated ? 'proofMap.stale.focus'
      : focus ? 'proofMap.goToFocus' : 'proofMap.tree.focus';
    if (focus) {
      unfocusItem.tooltip = `Unfocus ${focus}: back to the whole proof`;
      unfocusItem.show();
    } else {
      unfocusItem.hide();
    }
    const gap = data.between.length
      ? `\n${data.between.length} open between reviewed definitions` : '';
    status.tooltip = data.agdaError
      ? `Agda failed; showing the last checked state.\n\n${firstLine(data.agdaError)}`
      : `Proof Map: definitions under ${def(data.root) ? def(data.root).name : data.root}${gap}` +
        (outdated ? `\n${outdated} reviews out of date: click to list them.`
          : focus ? `\nClick to go to ${focus}.` : '');
    status.show();
    const crumb = breadcrumb();
    treeView.message = [
      data.agdaError && 'Agda failed: showing the last checked state (see Output → Proof Map).',
      usersOf() && `Definitions that use ${def(usersOf()).name}, upwards.`,
      !usersOf() && crumb && `Focused on ${crumb}.`,
    ].filter(Boolean).join(' ') || undefined;
    nextView.message = nextUpView.message = crumb ? `Only within ${crumb}.` : undefined;
  });

  const onCheck = e => {
    const done = [], undo = [];
    for (const [el, s] of e.items) {
      (s === vscode.TreeItemCheckboxState.Checked ? done : undo).push(el.qn);
    }
    mark(done, true).then(() => mark(undo, false));
  };

  // The definition at the cursor: the last one starting at or above it.
  const atCursor = () => {
    const ed = vscode.window.activeTextEditor;
    if (!ed || !data) return null;
    const rel = path.relative(folder, ed.document.uri.fsPath).split(path.sep).join('/');
    const line = ed.selection.active.line;
    let best = null;
    for (const [k, d] of Object.entries(data.defs)) {
      if (d.path !== rel) continue;
      const at = locate(ed.document, d);
      if (at <= line && (!best || at > best.at)) best = { k, at };
    }
    return best && best.k;
  };

  // From a tree item, a CodeLens (a name) or the editor (nothing).
  const target = arg => (arg && arg.qn) || (typeof arg === 'string' && arg) || atCursor();

  // The Agda file meant: from the explorer or an editor title (a Uri), a
  // tree item (its definition's file), a CodeLens ({ file }) or the editor.
  const fileOf = arg => {
    let p = null;
    if (arg instanceof vscode.Uri) p = arg.fsPath;
    else if (arg && arg.qn && def(arg.qn)) return def(arg.qn).path;
    else if (arg && arg.file) return arg.file;
    else if (vscode.window.activeTextEditor) {
      p = vscode.window.activeTextEditor.document.uri.fsPath;
    }
    return p && p.endsWith('.agda')
      ? path.relative(folder, p).split(path.sep).join('/') : null;
  };

  const markFile = async arg => {
    const rel = fileOf(arg);
    if (!rel || !data) return;
    const fresh = Object.entries(data.defs)
      .filter(([, d]) => d.path === rel && d.status !== 'done').map(([k]) => k);
    if (!fresh.length) {
      vscode.window.showInformationMessage(`Proof Map: everything in ${rel} is already reviewed.`);
      return;
    }
    try {
      reportRenames(await run(['--cached', 'done', rel]));
    } catch (e) {
      vscode.window.showErrorMessage(`Proof Map: ${firstLine(e.message)}`);
      return;
    }
    await refresh(false);
    vscode.window.showInformationMessage(
      `Proof Map: marked ${fresh.length} definition${fresh.length > 1 ? 's' : ''} in ${rel} as reviewed.`,
      'Undo').then(c => c && mark(fresh, false));
  };

  const unmarkFile = async arg => {
    const rel = fileOf(arg);
    if (!rel || !data) return;
    const marked = Object.values(data.defs).filter(d => d.path === rel && d.reviewed);
    if (!marked.length) return;
    const ok = await vscode.window.showWarningMessage(
      `Remove the ${marked.length} review mark${marked.length > 1 ? 's' : ''} in ${rel}?`,
      { modal: true }, 'Remove');
    if (ok !== 'Remove') return;
    try {
      await run(['--cached', 'undo', rel]);
    } catch (e) {
      vscode.window.showErrorMessage(`Proof Map: ${firstLine(e.message)}`);
    }
    await refresh(false);
  };

  // Moves the cursor to the next (dir > 0) or previous unreviewed
  // definition of the active editor, wrapping around at the ends.
  const stepUnreviewed = dir => {
    const ed = vscode.window.activeTextEditor;
    if (!ed || !data) return null;
    const list = unreviewedIn(ed.document);
    if (!list.length) {
      vscode.window.showInformationMessage('Proof Map: everything in this file is reviewed.');
      return null;
    }
    const cur = ed.selection.active.line;
    const i = dir > 0
      ? Math.max(list.findIndex(u => u.line > cur), 0)
      : (list.findLastIndex(u => u.line < cur) + list.length) % list.length;
    const pos = new vscode.Position(list[i].line, 0);
    ed.selection = new vscode.Selection(pos, pos);
    ed.revealRange(new vscode.Range(pos, pos), vscode.TextEditorRevealType.InCenterIfOutsideViewport);
    vscode.window.setStatusBarMessage(
      `Proof Map: ${list[i].d.name}, ${i + 1} of ${list.length} unreviewed in this file`, 4000);
    return list[i].qn;
  };

  // A quick pick of the unreviewed definitions of a file, in file order.
  const listUnreviewed = async arg => {
    const rel = fileOf(arg);
    if (!rel || !data) return;
    const doc = await vscode.workspace.openTextDocument(vscode.Uri.file(path.join(folder, rel)));
    const list = unreviewedIn(doc);
    if (!list.length) {
      vscode.window.showInformationMessage(`Proof Map: everything in ${rel} is reviewed.`);
      return;
    }
    const total = Object.values(data.defs).filter(d => d.path === rel).length;
    const pick = await vscode.window.showQuickPick(list.map(u => ({
      label: `${u.d.status === 'stale' ? '$(warning)' : '$(circle-large-outline)'} ${u.d.name}`,
      description: u.d.status === 'stale'
        ? `line ${u.line + 1} · changed since its review on ${u.d.reviewed.date}`
        : `line ${u.line + 1}`,
      u,
    })), {
      title: `${total - list.length}/${total} reviewed in ${rel}`,
      placeHolder: `Go to one of the ${list.length} unreviewed definitions`,
      matchOnDescription: true,
    });
    if (!pick) return;
    const range = new vscode.Range(pick.u.line, 0, pick.u.line, 0);
    await vscode.window.showTextDocument(doc, { selection: range });
  };

  // Accepting a triage group re-marks its members (those still as triaged)
  // through `proof-map accept`. Undo puts the ledger back as it was, unless
  // it has changed again since.
  // Accept triaged reviews by group ids, risk levels, definitions or old
  // names, through `proof-map accept`. Undo puts the ledger back as it was,
  // unless it has changed again since.
  const acceptNames = async (names, n, what) => {
    const before = readLedger();
    try {
      reportRenames(await run(['--cached', 'accept', ...names]));
    } catch (e) {
      vscode.window.showErrorMessage(`Proof Map: ${firstLine(e.message)}`);
      return;
    }
    await refresh(false);
    const after = readLedger();
    vscode.window.showInformationMessage(
      `Proof Map: accepted ${n === 1 ? what : `the ${n} reviews of ${what}`}.`, 'Undo').then(async c => {
      if (c !== 'Undo' || before === null) return;
      if (readLedger() !== after) {
        vscode.window.showWarningMessage('Proof Map: the ledger has changed since; not undone.');
        return;
      }
      fs.writeFileSync(ledgerPath(), before);
      await refresh(false);
    });
  };

  // A group, or every group of a risk level, from the view.
  const acceptGroup = async el => {
    const groups = el && (el.group ? [el.group] : el.groups);
    if (!groups) return;
    await acceptNames(groups.map(g => g.id), groups.reduce((k, g) => k + g.items.length, 0),
      el.group ? `"${el.group.title}"` : `${el.risk} risk`);
  };

  // The re-review tab: one panel in the editor area, redrawn on each refresh.
  let panel = null;
  let rendered = null;            // the page's last report, for the tests
  const renderWaiters = [];
  const postModel = () => panel && panel.webview.postMessage({ type: 'model', model: reviewModel() });
  const openReview = () => {
    if (panel) { panel.reveal(); return; }
    const media = vscode.Uri.file(path.join(context.extensionPath, 'media'));
    panel = vscode.window.createWebviewPanel('proofMap.review', 'Re-review',
      vscode.ViewColumn.Active, { enableScripts: true, retainContextWhenHidden: true,
        localResourceRoots: [media] });
    panel.iconPath = vscode.Uri.joinPath(media, 'icon.svg');
    const web = panel.webview;
    const nonce = [...Array(24)].map(() => Math.floor(Math.random() * 36).toString(36)).join('');
    web.html = `<!DOCTYPE html><html lang="en"><head><meta charset="UTF-8">
      <meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src ${web.cspSource}; script-src 'nonce-${nonce}';">
      <meta name="viewport" content="width=device-width, initial-scale=1.0">
      <link rel="stylesheet" href="${web.asWebviewUri(vscode.Uri.joinPath(media, 'review.css'))}">
      <title>Re-review</title></head><body><div id="root"></div>
      <script nonce="${nonce}" src="${web.asWebviewUri(vscode.Uri.joinPath(media, 'review.js'))}"></script>
      </body></html>`;
    web.onDidReceiveMessage(async m => {
      if (m.type === 'ready') postModel();
      else if (m.type === 'rendered') {
        rendered = m;
        renderWaiters.splice(0).forEach(f => f(m));
      } else if (m.type === 'open') {
        const d = def(m.qname);
        const o = !d && (data.orphans || []).find(x => x.qname === m.qname);
        if (d) openDef(m.qname);
        else if (o && o.renamedTo) openDef(o.renamedTo);
        else if (o && o.path) vscode.window.showTextDocument(vscode.Uri.file(path.join(folder, o.path)));
      } else if (m.type === 'diff') showDiff(m.qname);
      else if (m.type === 'accept') acceptNames(m.names, m.n, m.what);
      else if (m.type === 'forget') {
        try { await run(['--cached', 'undo', m.qname]); } catch (e) {
          vscode.window.showErrorMessage(`Proof Map: ${firstLine(e.message)}`);
        }
        await refresh(false);
      } else if (m.type === 'rereview') vscode.commands.executeCommand('proofMap.triageWithClaude');
    });
    panel.onDidDispose(() => { panel = null; });
  };
  const nextRender = () => new Promise(resolve => renderWaiters.push(resolve));

  const showUsers = async arg => {
    const qn = target(arg);
    if (!qn) return;
    await state.update('usersOf', qn);
    setContext();
    listeners.forEach(f => f());
    await vscode.commands.executeCommand('proofMap.tree.focus');
  };

  const reveal = async arg => {
    const qn = target(arg);
    if (!qn) return;
    if (usersOf() && !tree.pathTo(qn)) {
      await state.update('usersOf', undefined);
      setContext();
      listeners.forEach(f => f());
    }
    const el = tree.pathTo(qn);
    if (!el) {
      const d = def(qn);
      const name = d ? d.name : qn;
      // Base and Prelude are tracked but folded: the tree only enters them
      // when focused on one of their definitions.
      if (d && d.folded && !(def(treeRoot()) && def(treeRoot()).folded)) {
        vscode.window.showInformationMessage(
          `Proof Map: ${name} is in ${moduleShort(d)}, which the tree does not expand. ` +
          'Focus on it to see its tree, or use Show Users.', 'Focus', 'Show Users')
          .then(c => c === 'Focus' ? vscode.commands.executeCommand('proofMap.setRoot', qn)
            : c === 'Show Users' ? showUsers(qn) : undefined);
        return;
      }
      vscode.window.showInformationMessage(
        `Proof Map: ${name} is not under the current root` +
        (openOnly() ? ' (or is hidden as reviewed)' : '') + '.');
      return;
    }
    await treeView.reveal(el, { select: true, focus: false, expand: false });
  };

  const sub = (...ds) => context.subscriptions.push(...ds);
  sub(treeView, nextView, nextUpView, staleView, staleChanged, staleRemoved, openRuler, status, unfocusItem, output,
    staleView.onDidChangeCheckboxState(e => onCheck(e)),
    vscode.window.onDidChangeVisibleTextEditors(highlightStale),
    vscode.workspace.onDidChangeTextDocument(e => {
      if (e.document.uri.fsPath.endsWith('.agda')) highlightStale();
    }),
    vscode.commands.registerCommand('proofMap.forgetMark', async el => {
      if (!el || !el.orphan) return;
      try {
        await run(['--cached', 'undo', el.orphan.qname]);
      } catch (e) {
        vscode.window.showErrorMessage(`Proof Map: ${firstLine(e.message)}`);
      }
      await refresh(false);
    }),
    treeView.onDidChangeCheckboxState(onCheck),
    nextView.onDidChangeCheckboxState(onCheck),
    nextUpView.onDidChangeCheckboxState(onCheck),
    vscode.window.registerFileDecorationProvider(decorations),
    vscode.languages.registerCodeLensProvider(
      [{ language: 'agda', scheme: 'file' }, { pattern: '**/*.agda', scheme: 'file' }],
      lenses),
    vscode.commands.registerCommand('proofMap.refresh', () => refresh(true)),
    vscode.commands.registerCommand('proofMap.open', openDef),
    vscode.commands.registerCommand('proofMap.showOpenOnly', async () => {
      await state.update('openOnly', true); setContext(); listeners.forEach(f => f());
    }),
    vscode.commands.registerCommand('proofMap.showAll', async () => {
      await state.update('openOnly', false); setContext(); listeners.forEach(f => f());
    }),
    // Focus on a branch: from a tree item, or the definition at the cursor.
    vscode.commands.registerCommand('proofMap.setRoot', async arg => {
      const qn = target(arg);
      if (!qn) return;
      await state.update('usersOf', undefined);
      await state.update('root', qn); setContext(); await refresh(false);
      await vscode.commands.executeCommand('proofMap.tree.focus');
    }),
    vscode.commands.registerCommand('proofMap.resetRoot', async () => {
      await state.update('usersOf', undefined);
      await state.update('root', undefined); setContext(); await refresh(false);
    }),
    // Unfocus: back to the whole proof (and out of users mode).
    vscode.commands.registerCommand('proofMap.unfocus', () =>
      vscode.commands.executeCommand('proofMap.resetRoot')),
    vscode.commands.registerCommand('proofMap.showUsers', showUsers),
    vscode.commands.registerCommand('proofMap.goToFocus', () => data && openDef(data.root)),
    vscode.commands.registerCommand('proofMap.markFile', markFile),
    vscode.commands.registerCommand('proofMap.nextUnreviewed', () => stepUnreviewed(1)),
    vscode.commands.registerCommand('proofMap.previousUnreviewed', () => stepUnreviewed(-1)),
    vscode.commands.registerCommand('proofMap.listUnreviewed', listUnreviewed),
    vscode.commands.registerCommand('proofMap.acceptGroup', acceptGroup),
    vscode.commands.registerCommand('proofMap.openReview', openReview),
    // The diff of a stale definition: from a tree item (a definition or an
    // old mark), a CodeLens (a name), or the definition at the cursor.
    vscode.commands.registerCommand('proofMap.showDiff', arg =>
      showDiff((arg && arg.orphan && arg.orphan.qname) || target(arg))),
    vscode.workspace.registerTextDocumentContentProvider('proofmap-reviewed', versionDocs),
    vscode.workspace.registerTextDocumentContentProvider('proofmap-now', versionDocs),
    vscode.commands.registerCommand('proofMap.triageWithClaude', async () => {
      await vscode.env.clipboard.writeText('/rereview');
      vscode.window.showInformationMessage('Proof Map: copied /rereview. Run it in ' +
        'Claude Code to have the stale reviews explained and grouped by cause and risk.');
    }),
    vscode.commands.registerCommand('proofMap.unmarkFile', unmarkFile),
    vscode.commands.registerCommand('proofMap.markWithNote', async el => {
      const d = def(el.qn);
      const note = await vscode.window.showInputBox({
        prompt: `Review note for ${d.name}`,
        value: d.reviewed ? d.reviewed.note : '',
      });
      if (note !== undefined) await mark([el.qn], true, note);
    }),
    vscode.commands.registerCommand('proofMap.toggleReview', qn => {
      const d = def(qn);
      if (d) return mark([qn], d.status !== 'done');
    }),
    vscode.commands.registerCommand('proofMap.reveal', reveal),
    vscode.workspace.onDidSaveTextDocument(doc => {
      if (doc.fileName.endsWith('.agda')) refresh(true);
    }),
    vscode.workspace.onDidChangeConfiguration(e => {
      if (e.affectsConfiguration('proofMap')) refresh(false);
    }),
  );
  const ledger = vscode.workspace.createFileSystemWatcher(
    new vscode.RelativePattern(folder, 'docs/review.tsv'));
  const ledgerChanged = () => { if (readLedger() !== seenLedger) refresh(false); };
  sub(ledger, ledger.onDidChange(ledgerChanged),
    ledger.onDidCreate(ledgerChanged),
    ledger.onDidDelete(ledgerChanged));
  const triageFile = process.env.PROOF_MAP_TRIAGE ||
    path.join(process.env.PROOF_MAP_BUILD || path.join(folder, '_build'), 'proof-map-triage.json');
  const triage = vscode.workspace.createFileSystemWatcher(new vscode.RelativePattern(
    vscode.Uri.file(path.dirname(triageFile)), path.basename(triageFile)));
  sub(triage, triage.onDidChange(() => refresh(false)),
    triage.onDidCreate(() => refresh(false)),
    triage.onDidDelete(() => refresh(false)));

  refresh(true);
  // For the tests in test/.
  return { refresh, mark, reveal, showUsers, markFile, unmarkFile, tree, next, nextUp, lenses, treeView,
    setFocus: qn => vscode.commands.executeCommand('proofMap.setRoot', { qn }),
    decorations,
    nextView, unfocusItem, staleList, staleView, staleRanges, unreviewedIn, acceptGroup,
    openReview, nextRender, reviewModel, get rendered() { return rendered; }, get reviewPanel() { return panel; },
    get data() { return data; } };
}

function deactivate() {}

module.exports = { activate, deactivate };
