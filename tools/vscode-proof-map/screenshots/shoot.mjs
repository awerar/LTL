// node shoot.mjs DIR OUT: connects to VS Code's window over Chromium's
// DevTools protocol (port 9333), sizes it to the scene's width and height
// (1280x720 unless given) at twice the pixels,
// waits for DIR/ready (scene.js), and saves a screenshot to OUT without the
// title bar, which in a test instance reads "[Extension Development Host]".
import fs from 'node:fs';
const [dir, out] = process.argv.slice(2);
const scene = JSON.parse(fs.readFileSync(new URL('scenes.json', import.meta.url)))[process.env.SCENE] || {};
const W = scene.width || 1280, H = scene.height || 720, titleBar = 34;
const sleep = ms => new Promise(r => setTimeout(r, ms));

let page;
for (let i = 0; i < 300 && !page; i++) {
  try {
    const list = await (await fetch('http://127.0.0.1:9333/json/list')).json();
    page = list.find(t => t.type === 'page' && /workbench/.test(t.url));
  } catch {}
  if (!page) await sleep(500);
}
if (!page) { console.error('VS Code\'s window did not appear on port 9333'); process.exit(1); }

const ws = new WebSocket(page.webSocketDebuggerUrl);
await new Promise(r => ws.addEventListener('open', r));
let id = 0;
const waiting = new Map();
ws.addEventListener('message', e => {
  const m = JSON.parse(e.data);
  if (waiting.has(m.id)) { waiting.get(m.id)(m); waiting.delete(m.id); }
});
const send = (method, params = {}) => new Promise(r => {
  const i = ++id;
  waiting.set(i, r);
  ws.send(JSON.stringify({ id: i, method, params }));
});

await send('Emulation.setDeviceMetricsOverride', { width: W, height: H, deviceScaleFactor: 2, mobile: false });
for (let i = 0; i < 900 && !fs.existsSync(`${dir}/ready`); i++) await sleep(200);
await sleep(1500);
const shot = await send('Page.captureScreenshot', {
  format: 'png', clip: { x: 0, y: titleBar, width: W, height: H - titleBar, scale: 1 } });
ws.close();
if (!shot.result) { console.error(JSON.stringify(shot)); process.exit(1); }
fs.writeFileSync(out, Buffer.from(shot.result.data, 'base64'));
console.log('wrote', out);
