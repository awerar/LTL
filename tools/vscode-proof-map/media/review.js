// The re-review tab's page. It draws the model the extension posts (risk
// levels, Claude's groups, their items with both versions of the source) and
// sends back what the user does: open, diff, accept. Which groups and diffs
// are open, and the filter, survive a redraw (vscode.setState).
(function () {
  const vscode = acquireVsCodeApi();
  const state = Object.assign({ closed: {}, diffs: {}, filter: '' }, vscode.getState() || {});
  const save = () => vscode.setState(state);
  const root = document.getElementById('root');
  let model = null;

  const esc = s => String(s === undefined || s === null ? '' : s)
    .replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

  // --- Diffs -------------------------------------------------------------

  // Longest common subsequence of two arrays, as a list of operations
  // ['eq' | 'del' | 'ins', item].
  function lcs(a, b) {
    const n = a.length, m = b.length;
    const t = Array.from({ length: n + 1 }, () => new Uint16Array(m + 1));
    for (let i = n - 1; i >= 0; i--) {
      for (let j = m - 1; j >= 0; j--) {
        t[i][j] = a[i] === b[j] ? t[i + 1][j + 1] + 1 : Math.max(t[i + 1][j], t[i][j + 1]);
      }
    }
    const ops = [];
    let i = 0, j = 0;
    while (i < n && j < m) {
      if (a[i] === b[j]) { ops.push(['eq', a[i]]); i++; j++; }
      else if (t[i + 1][j] >= t[i][j + 1]) ops.push(['del', a[i++]]);
      else ops.push(['ins', b[j++]]);
    }
    while (i < n) ops.push(['del', a[i++]]);
    while (j < m) ops.push(['ins', b[j++]]);
    return ops;
  }

  // A pair of changed lines, with the words that differ marked.
  function wordDiff(oldLine, newLine) {
    const split = s => s.split(/(\s+|[(){};])/).filter(w => w !== '');
    const ops = lcs(split(oldLine), split(newLine));
    let del = '', ins = '';
    for (const [op, w] of ops) {
      if (op === 'eq') { del += esc(w); ins += esc(w); }
      else if (op === 'del') del += /^\s+$/.test(w) ? esc(w) : `<mark>${esc(w)}</mark>`;
      else ins += /^\s+$/.test(w) ? esc(w) : `<mark>${esc(w)}</mark>`;
    }
    return [del, ins];
  }

  // The definition as reviewed against as it is now, unchanged runs longer
  // than six lines folded.
  function renderDiff(before, after) {
    if (!before && !after) return '<div class="nodiff">No copy of the reviewed version to compare with.</div>';
    const ops = lcs(before || [], after || []);
    const out = [];
    for (let k = 0; k < ops.length;) {
      if (ops[k][0] === 'eq') {
        let e = k;
        while (e < ops.length && ops[e][0] === 'eq') e++;
        const run = ops.slice(k, e);
        const keep = run.length > 6 ? [...run.slice(0, 2), null, ...run.slice(-2)] : run;
        for (const r of keep) {
          out.push(r ? `<div class="l eq">${esc(r[1])}</div>`
            : `<div class="gap">⋯ ${run.length - 4} unchanged lines</div>`);
        }
        k = e;
        continue;
      }
      const dels = [], inss = [];
      while (k < ops.length && ops[k][0] !== 'eq') {
        (ops[k][0] === 'del' ? dels : inss).push(ops[k][1]);
        k++;
      }
      const pairs = Math.min(dels.length, inss.length);
      const d = [], i = [];
      for (let p = 0; p < pairs; p++) {
        const [x, y] = wordDiff(dels[p], inss[p]);
        d.push(x); i.push(y);
      }
      for (const x of dels.slice(pairs)) d.push(`<mark>${esc(x)}</mark>`);
      for (const y of inss.slice(pairs)) i.push(`<mark>${esc(y)}</mark>`);
      for (const x of d) out.push(`<div class="l del">${x}</div>`);
      for (const y of i) out.push(`<div class="l ins">${y}</div>`);
    }
    return `<pre class="diff">${out.join('')}</pre>`;
  }

  // --- Page --------------------------------------------------------------

  const KIND = { changed: '±', moved: '→', removed: '✕' };

  function itemRows(item, accept) {
    const open = !!state.diffs[item.qname];
    const acceptButton = accept
      ? `<button class="primary" data-act="accept" data-names="${esc(item.qname)}" data-what="${esc(item.label)}" data-n="1">Accept</button>`
      : (item.kind === 'changed'
        ? `<button class="primary" data-act="accept" data-names="${esc(item.qname)}" data-what="${esc(item.label)}" data-n="1">Mark reviewed</button>`
        : `<button data-act="forget" data-name="${esc(item.qname)}">Forget mark</button>`);
    const hay = `${item.label} ${item.summary} ${item.module}`.toLowerCase();
    return `<tr class="item kind-${item.kind}" data-hay="${esc(hay)}" data-q="${esc(item.qname)}">
      <td class="kind" title="${item.kind}">${KIND[item.kind]}</td>
      <td class="name"><a data-act="open" data-q="${esc(item.qname)}" title="${esc(item.where)}">${esc(item.label)}</a></td>
      <td class="summary">${esc(item.summary)}</td>
      <td class="module">${esc(item.module)}</td>
      <td class="actions">
        <button class="link" data-act="toggle" data-q="${esc(item.qname)}">${open ? 'Hide diff' : 'Diff'}</button>
        <button class="link" data-act="diff" data-q="${esc(item.qname)}" title="Side by side in a diff editor">↗</button>
        ${acceptButton}
      </td></tr>
      <tr class="diffrow${open ? '' : ' hidden'}" data-for="${esc(item.qname)}"><td colspan="5">${open ? renderDiff(item.reviewed, item.current) : ''}</td></tr>`;
  }

  function groupCard(g) {
    const open = !state.closed[g.id];
    const n = g.items.length;
    return `<details class="group" data-id="${esc(g.id)}" ${open ? 'open' : ''}>
      <summary>
        <span class="title">${esc(g.title)}</span><span class="count">${n}</span>
        <span class="spacer"></span>
        <button data-act="diffs" data-id="${esc(g.id)}">Show all diffs</button>
        <button class="primary" data-act="accept" data-names="${esc(g.id)}" data-what="&quot;${esc(g.title)}&quot;" data-n="${n}">Accept group</button>
      </summary>
      <div class="why">${esc(g.why)}</div>
      <table class="items">${g.items.map(i => itemRows(i, true)).join('')}</table>
    </details>`;
  }

  function render() {
    if (!model) { root.innerHTML = '<p class="empty">Loading…</p>'; return; }
    const risks = model.risks.map(r => {
      const n = r.groups.reduce((k, g) => k + g.items.length, 0);
      return `<section class="risk risk-${r.risk}">
        <h2><span class="dot"></span>${esc(r.label)}<span class="count">${n} in ${r.groups.length} group${r.groups.length > 1 ? 's' : ''}</span>
          <span class="spacer"></span>
          <button class="primary" data-act="accept" data-names="${esc(r.groups.map(g => g.id).join(' '))}" data-what="${esc(r.label.toLowerCase())}" data-n="${n}">Accept all ${esc(r.label.toLowerCase())}</button></h2>
        <p class="meaning">${esc(r.text)}</p>
        ${r.groups.map(groupCard).join('')}
      </section>`;
    }).join('');
    const rest = model.untriaged.length ? `<section class="risk risk-untriaged">
        <h2><span class="dot"></span>${model.triage ? 'Not triaged' : 'Out of date'}<span class="count">${model.untriaged.length}</span></h2>
        <p class="meaning">${model.triage ? 'Changed since the triage, or not in it. Run /rereview again to have Claude group these.'
          : 'No triage yet. Triage with Claude to have these explained and grouped by cause and risk.'}</p>
        <details class="group" data-id="__rest" ${state.closed.__rest ? '' : 'open'}><summary><span class="title">Each on its own</span><span class="count">${model.untriaged.length}</span></summary>
        <table class="items">${model.untriaged.map(i => itemRows(i, false)).join('')}</table></details>
      </section>` : '';
    const body = model.total === 0
      ? '<p class="empty">Every review is up to date.</p>' : risks + rest;
    root.innerHTML = `<header>
        <h1>Re-review</h1>
        <span class="stats">${model.total} out of date${model.created ? ` · triaged ${esc(model.created)}` : ''}</span>
        <input id="filter" type="search" placeholder="Filter by name, summary or module" value="${esc(state.filter)}">
        <button data-act="rereview" title="Copy /rereview for Claude Code">Triage with Claude</button>
      </header>${body}`;
    applyFilter();
    const rows = root.querySelectorAll('tr.item').length;
    vscode.postMessage({ type: 'rendered', groups: root.querySelectorAll('details.group').length, rows });
  }

  function applyFilter() {
    const f = state.filter.trim().toLowerCase();
    for (const tr of root.querySelectorAll('tr.item')) {
      const hide = f && !tr.dataset.hay.includes(f);
      tr.classList.toggle('hidden', !!hide);
      const d = tr.nextElementSibling;
      if (d && d.classList.contains('diffrow')) d.classList.toggle('hidden', !!hide || !state.diffs[tr.dataset.q]);
    }
    for (const g of root.querySelectorAll('details.group')) {
      g.classList.toggle('hidden', !!f && !g.querySelector('tr.item:not(.hidden)'));
    }
    for (const s of root.querySelectorAll('section.risk')) {
      s.classList.toggle('hidden', !!f && !s.querySelector('details.group:not(.hidden)'));
    }
  }

  const findItem = q => {
    for (const r of model.risks) for (const g of r.groups) for (const i of g.items) if (i.qname === q) return i;
    return model.untriaged.find(i => i.qname === q);
  };

  function toggleDiff(q, show) {
    state.diffs[q] = show === undefined ? !state.diffs[q] : show;
    if (!state.diffs[q]) delete state.diffs[q];
    const tr = root.querySelector(`tr.diffrow[data-for="${CSS.escape(q)}"]`);
    const item = findItem(q);
    if (tr && item) {
      tr.firstElementChild.innerHTML = state.diffs[q] ? renderDiff(item.reviewed, item.current) : '';
      tr.classList.toggle('hidden', !state.diffs[q]);
      const b = root.querySelector(`button[data-act="toggle"][data-q="${CSS.escape(q)}"]`);
      if (b) b.textContent = state.diffs[q] ? 'Hide diff' : 'Diff';
    }
  }

  root.addEventListener('click', e => {
    const el = e.target.closest('[data-act]');
    if (!el) return;
    const act = el.dataset.act;
    if (el.closest('summary')) e.preventDefault();   // buttons do not fold the card
    if (act === 'open') vscode.postMessage({ type: 'open', qname: el.dataset.q });
    else if (act === 'diff') vscode.postMessage({ type: 'diff', qname: el.dataset.q });
    else if (act === 'toggle') { toggleDiff(el.dataset.q); save(); }
    else if (act === 'diffs') {
      const card = root.querySelector(`details.group[data-id="${CSS.escape(el.dataset.id)}"]`);
      const qs = [...card.querySelectorAll('tr.item')].map(tr => tr.dataset.q);
      const show = qs.some(q => !state.diffs[q]);
      for (const q of qs) toggleDiff(q, show);
      el.textContent = show ? 'Hide all diffs' : 'Show all diffs';
      card.open = true;
      save();
    } else if (act === 'accept') {
      vscode.postMessage({ type: 'accept', names: el.dataset.names.split(' '),
        what: el.dataset.what, n: Number(el.dataset.n) });
    } else if (act === 'forget') vscode.postMessage({ type: 'forget', qname: el.dataset.name });
    else if (act === 'rereview') vscode.postMessage({ type: 'rereview' });
  });
  root.addEventListener('toggle', e => {
    const g = e.target;
    if (g.matches && g.matches('details.group')) {
      if (g.open) delete state.closed[g.dataset.id]; else state.closed[g.dataset.id] = true;
      save();
    }
  }, true);
  root.addEventListener('input', e => {
    if (e.target.id === 'filter') { state.filter = e.target.value; save(); applyFilter(); }
  });

  window.addEventListener('message', e => {
    if (e.data.type === 'model') {
      const focused = document.activeElement && document.activeElement.id === 'filter';
      const y = window.scrollY;
      model = e.data.model;
      render();
      window.scrollTo(0, y);
      if (focused) {
        const f = document.getElementById('filter');
        f.focus();
        f.setSelectionRange(f.value.length, f.value.length);
      }
    }
  });
  render();
  vscode.postMessage({ type: 'ready' });
})();
