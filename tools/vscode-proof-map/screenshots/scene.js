// Sets up one scene of scenes.json (the environment's SCENE) in VS Code
// through the extension's API and commands, writes SHOOT_DIR/ready for
// shoot.mjs, and keeps the window open until SHOOT_DIR/done appears.
// A scene may name:
//   width, height  the window's size (shoot.mjs), 1280x720 by default
//   hide    views to remove (proofMap.next, outline, …)
//   widen   steps to widen the focused side bar by
//   move    { views, to }: views to move into another view container, such
//           as the secondary side bar's (workbench.panel.chat)
//   focus   a definition to focus the tree on (Focus on This Branch)
//   reveal  definitions to reveal, and so expand, in the tree
//   stale   true to show the Changed since review view
//   sidebar a command that shows a container in the primary side bar
//   explore files to reveal, and so expand, in the explorer
//   open    a definition to open in the editor, `above` lines below the top
const vscode = require('vscode');
const fs = require('fs');
const path = require('path');
const dir = process.env.SHOOT_DIR;
const logs = [];
const log = s => { logs.push(s); fs.writeFileSync(path.join(dir, 'scene.log'), logs.join('\n') + '\n'); };
const sleep = ms => new Promise(r => setTimeout(r, ms));
const run = c => vscode.commands.executeCommand(c);

exports.run = async () => {
  try {
    const scene = JSON.parse(fs.readFileSync(path.join(__dirname, 'scenes.json'), 'utf8'))[process.env.SCENE];
    if (!scene) throw new Error(`no scene ${process.env.SCENE} in scenes.json`);
    const ext = vscode.extensions.all.find(e => e.packageJSON.name === 'proof-map');
    const api = await ext.activate();
    await api.refresh(true);
    const defs = api.data.defs;
    const root = vscode.workspace.workspaceFolders[0].uri.fsPath;
    const qn = name => {
      const q = Object.keys(defs).find(k => defs[k].name === name);
      if (!q) throw new Error(`no definition ${name}`);
      return q;
    };
    await run('workbench.action.closeAllEditors');
    await run('workbench.action.closePanel');
    await run('workbench.action.closeAuxiliaryBar');
    // The container's views exist only once it has been shown.
    await run('proofMap.tree.focus');
    await sleep(1000);
    for (const v of scene.hide || []) await run(v + '.removeView');
    if (scene.move) {
      await vscode.commands.executeCommand('vscode.moveViews',
        { viewIds: scene.move.views, destinationId: scene.move.to });
      await sleep(1000);
    }
    for (let i = 0; i < (scene.widen || 0); i++) await run('workbench.action.increaseViewSize');
    if (scene.focus) await api.setFocus(qn(scene.focus));
    for (const n of scene.reveal || []) { await api.reveal(qn(n)); await sleep(300); }
    if (scene.stale) await run('proofMap.stale.focus');
    if (scene.sidebar) {
      await run(scene.sidebar);
      await sleep(500);
      // Views of that container, such as the explorer's outline, go only now.
      for (const v of scene.hide || []) await run(v + '.removeView');
    }
    for (const f of scene.explore || []) {
      await vscode.commands.executeCommand('revealInExplorer', vscode.Uri.file(path.join(root, f)));
      await sleep(300);
    }
    if (scene.open) {
      await vscode.commands.executeCommand('proofMap.open', qn(scene.open));
      const ed = vscode.window.activeTextEditor;
      const line = ed.selection.active.line;
      const top = Math.max(0, line - (scene.above || 3));
      ed.revealRange(new vscode.Range(top, 0, line, 0), vscode.TextEditorRevealType.AtTop);
      // The cursor off the definition, so that nothing in it is highlighted.
      ed.selection = new vscode.Selection(top, 0, top, 0);
    }
    log(`scene ${process.env.SCENE} set up`);
    await sleep(4000);   // CodeLenses and decorations
  } catch (e) {
    log('error ' + (e.stack || e));
  }
  fs.writeFileSync(path.join(dir, 'ready'), '');
  for (let i = 0; i < 600 && !fs.existsSync(path.join(dir, 'done')); i++) await sleep(200);
};
