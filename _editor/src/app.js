// The /edit/ page: write a post in place, autosave it, publish it.

import { EditorState, Compartment } from '@codemirror/state';
import { EditorView, keymap, placeholder, drawSelection, dropCursor } from '@codemirror/view';
import { history, historyKeymap, defaultKeymap, indentMore, indentLess } from '@codemirror/commands';
import { syntaxHighlighting, HighlightStyle } from '@codemirror/language';
import { markdown, markdownLanguage, markdownKeymap } from '@codemirror/lang-markdown';
import { autocompletion, completionKeymap } from '@codemirror/autocomplete';
import { tags } from '@lezer/highlight';
import TurndownService from 'turndown';
import { liveMarkdown, setReading, configureLive, localImages } from './live.js';
import * as cmd from './commands.js';
import { createApi, AuthError, OfflineError } from './api.js';
import { toPublished, toShared, slugify } from './syntax.js';

const root = document.getElementById('editor');
const $ = sel => root.querySelector(sel);
const cfg = root.dataset;
const api = createApi(cfg.api.replace(/\/+$/, ''));
const base = cfg.base;
configureLive({ base });

const SAVE_DELAY = 1500;            // after typing stops
const VERSION_EVERY = 3 * 60000;    // history snapshots while writing
const LOCAL = 'post-draft:';
const LEGACY = 'make-post-draft-snapshot-v2';
const LAST = 'post-draft-last';

const store = {
  get(k) { try { return JSON.parse(localStorage.getItem(k)); } catch { return null; } },
  set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); return true; } catch { return false; } },
  del(k) { try { localStorage.removeItem(k); } catch { /* blocked */ } },
};

const today = () => { const d = new Date(); return new Date(d - d.getTimezoneOffset() * 60000).toISOString().slice(0, 10); };
const newId = () => 'draft-' + Date.now().toString(36) + '-' + Math.random().toString(36).slice(2, 8);
const clock = v => new Date(v).toLocaleTimeString(undefined, { hour: 'numeric', minute: '2-digit' });
const stamp = v => new Date(v).toLocaleString(undefined, { month: 'short', day: 'numeric', hour: 'numeric', minute: '2-digit' });
const day = v => (v ? new Date(v + 'T00:00:00').toLocaleDateString(undefined, { month: 'short', day: 'numeric', year: 'numeric' }) : '');

/* ------------------------------------------------------- The document --- */

let doc = blank();
let drafts = [], posts = [];
let view, loading = false, reading = false;
let saveTimer = 0, localTimer = 0, saving = null, savedKey = '', versionKey = '', versionAt = 0;

function blank() { return { id: newId(), source: '', sourceDate: '', serverAt: '' }; }
const titleEl = $('#post-title'), dateEl = $('#post-date');

const fields = () => ({ title: titleEl.value.replace(/\s*\n\s*/g, ' ').trim(), date: dateEl.value || today(), body: view.state.doc.toString() });
const keyOf = f => JSON.stringify([f.title, f.date, f.body]);
const isEmpty = f => !f.title && !f.body.trim();
const payload = f => ({ ...f, source_post_filename: doc.source, filename: doc.source || `${f.date}-${slugify(f.title)}.md` });

function status(text, kind = '') { const el = $('[data-status]'); el.textContent = text; el.dataset.kind = kind; }
let noteTimer = 0;
function note(text, { kind = '', actions = [], sticky = false } = {}) {
  const el = $('[data-note]');
  clearTimeout(noteTimer);
  el.replaceChildren(document.createTextNode(text));
  el.dataset.kind = kind;
  for (const a of actions) {
    const b = document.createElement(a.href ? 'a' : 'button');
    if (a.href) { b.href = a.href; b.target = '_blank'; b.rel = 'noopener'; } else { b.type = 'button'; b.onclick = a.run; }
    b.textContent = a.label;
    el.append(' ', b);
  }
  el.hidden = !text;
  if (text && !sticky && !actions.length) noteTimer = setTimeout(() => { el.hidden = true; }, 6000);
}
const failed = err => {
  if (err instanceof AuthError) return showSignIn('Your session ended. Sign in to keep saving. Nothing you wrote is lost.');
  note(err.message || 'Something went wrong.', { kind: 'error' });
};

function setFields(f) {
  loading = true;
  titleEl.value = f.title || '';
  dateEl.value = f.date || f.draft_date || today();
  view.setState(makeState(f.body || ''));
  loading = false;
  if (reading) view.dispatch({ effects: setReading.of(true) });
  growTitle();
  countWords();
}
function growTitle() { titleEl.style.height = 'auto'; titleEl.style.height = titleEl.scrollHeight + 'px'; }
function countWords() {
  const n = (view.state.doc.toString().replace(/\$\$[\s\S]*?\$\$|\]\([^)]*\)|<[^>]+>/g, ' ').match(/[\p{L}\p{N}][\p{L}\p{N}’'-]*/gu) || []).length;
  $('[data-words]').textContent = n === 1 ? '1 word' : `${n.toLocaleString()} words`;
}

function changed() {
  if (loading) return;
  countWords();
  clearTimeout(localTimer);
  localTimer = setTimeout(keepLocal, 250);
  if (keyOf(fields()) === savedKey) { status(doc.serverAt ? `Saved ${clock(doc.serverAt)}` : ''); return; }
  status('Unsaved');
  clearTimeout(saveTimer);
  saveTimer = setTimeout(save, SAVE_DELAY);
}

/** Every keystroke is kept in this browser first; the server copy follows. */
function keepLocal() {
  clearTimeout(localTimer);
  const f = fields();
  if (isEmpty(f) && !doc.serverAt) return;
  const dirty = keyOf(f) !== savedKey;
  if (dirty) store.set(LOCAL + doc.id, { ...f, source: doc.source, sourceDate: doc.sourceDate, serverAt: doc.serverAt, at: Date.now() });
  else store.del(LOCAL + doc.id);
  store.set(LAST, doc.id);
}

async function save({ version = false } = {}) {
  clearTimeout(saveTimer);
  while (saving) await saving;
  const f = fields(), key = keyOf(f), target = doc;
  if (isEmpty(f) && !target.serverAt) return true;
  const wantVersion = key !== versionKey && (version || Date.now() - versionAt > VERSION_EVERY);
  if (key === savedKey && !wantVersion) return true;
  status('Saving…');
  const run = (async () => {
    const r = wantVersion ? await api.saveVersion(target.id, payload(f)) : await api.saveDraft(target.id, payload(f));
    target.serverAt = r.saved_at || r.updated_at || new Date().toISOString();
    if (target !== doc) { store.del(LOCAL + target.id); return; }
    savedKey = key;
    if (wantVersion) { versionKey = key; versionAt = Date.now(); }
    keepLocal();
    const pending = keyOf(fields()) !== savedKey;
    status(pending ? 'Unsaved' : `Saved ${clock(target.serverAt)}`);
    touchDraft(target.id, f);
  })();
  saving = run.catch(() => {}).finally(() => { saving = null; });
  try { await run; return true; } catch (err) {
    keepLocal();
    if (err instanceof AuthError) { status('Saved in this browser only', 'warn'); failed(err); }
    else {
      status(err instanceof OfflineError ? 'Offline. Saved in this browser' : 'Saved in this browser only', 'warn');
      if (!(err instanceof OfflineError)) failed(err);
      clearTimeout(saveTimer);
      saveTimer = setTimeout(save, 15000);
    }
    return false;
  }
}

/* ------------------------------------------------------------ Library --- */

function touchDraft(id, f) {
  const row = { draft_id: id, title: f.title, draft_date: f.date, source_post_filename: doc.id === id ? doc.source : '', updated_at: new Date().toISOString() };
  drafts = [row, ...drafts.filter(d => d.draft_id !== id)];
  renderLibrary();
}

function row({ label, meta, current, open, remove, removeLabel }) {
  const li = document.createElement('li');
  const b = document.createElement('button');
  b.type = 'button'; b.className = 'lib-open';
  if (current) b.setAttribute('aria-current', 'true');
  const t = document.createElement('span'); t.textContent = label;
  const m = document.createElement('small'); m.textContent = meta;
  b.append(t, m); b.onclick = open;
  const x = document.createElement('button');
  x.type = 'button'; x.className = 'lib-delete'; x.textContent = 'Delete';
  x.setAttribute('aria-label', removeLabel); x.onclick = remove;
  li.append(b, x);
  return li;
}
function renderLibrary() {
  const own = drafts.filter(d => !d.source_post_filename);
  const list = $('[data-drafts]');
  list.replaceChildren(...own.map(d => row({
    label: d.title || 'Untitled', meta: d.updated_at ? stamp(d.updated_at) : '', current: d.draft_id === doc.id,
    open: () => guard(() => openDraft(d.draft_id)), remove: () => guard(() => removeDraft(d)), removeLabel: `Delete draft “${d.title || 'Untitled'}”`,
  })));
  $('[data-no-drafts]').hidden = own.length > 0;
  $('[data-posts]').replaceChildren(...posts.map(p => row({
    label: p.title || p.filename, meta: day(p.date), current: p.filename === doc.source,
    open: () => guard(() => openPost(p.filename)), remove: () => guard(() => removePost(p)), removeLabel: `Delete published post “${p.title}”`,
  })));
  $('[data-no-posts]').hidden = posts.length > 0;
  $('[data-publish]').textContent = doc.source ? 'Update post' : 'Publish';
  $('[data-kind]').textContent = doc.source ? 'Editing a published post' : 'Draft';
}
async function guard(fn) { try { await fn(); } catch (err) { failed(err); } }

// The API guesses a title from the file name until it has opened a post once.
// This page was built with the real ones.
const known = JSON.parse($('[data-titles]').textContent);
function realTitle(p) {
  const guess = p.filename.replace(/^\d{4}-\d{2}-\d{2}-|\.md$/g, '').split('-').filter(Boolean).map(w => w[0].toUpperCase() + w.slice(1).toLowerCase()).join(' ');
  return (!p.title || p.title === guess) && known[p.filename] ? known[p.filename] : p.title;
}

async function refreshLibrary() {
  const [d, p] = await Promise.allSettled([api.drafts(), api.posts()]);
  if (d.status === 'rejected') throw d.reason;
  drafts = d.value;
  if (p.status === 'fulfilled') posts = p.value.map(x => ({ ...x, title: realTitle(x) }));
  else if (p.reason instanceof AuthError) throw p.reason;
  else note('Published posts couldn’t be listed: ' + p.reason.message, { kind: 'error' });
  renderLibrary();
}

/** Leave the current document safely before showing another. */
async function leave() { keepLocal(); if (keyOf(fields()) !== savedKey) await save({ version: true }); note(''); }

function show(next, f, saved) {
  doc = next;
  setFields(f);
  savedKey = saved ? keyOf(saved) : '';
  versionKey = savedKey; versionAt = Date.now();
  status(keyOf(fields()) === savedKey && doc.serverAt ? `Saved ${clock(doc.serverAt)}` : '');
  store.set(LAST, doc.id);
  renderLibrary();
  document.querySelector('.book-nav').classList.remove('is-open');
  window.scrollTo(0, 0);
}

async function newPost() {
  await leave();
  show(blank(), { title: '', date: today(), body: '' });
  setReadingMode(false);
  titleEl.focus();
}

const clean = r => ({ title: r.title || '', date: r.draft_date || r.date || today(), body: r.body || '' });

async function openDraft(id, { leaving = true } = {}) {
  if (leaving) await leave();
  const local = store.get(LOCAL + id);
  let remote = null;
  try { remote = await api.draft(id); } catch (err) { if (!(err.status === 404 && local)) throw err; }
  const server = remote && clean(remote);
  const next = { id, source: remote?.source_post_filename || local?.source || '', sourceDate: local?.sourceDate || '', serverAt: remote?.updated_at || '' };
  if (local && (!server || keyOf(clean(local)) !== keyOf(server))) {
    // This browser holds words the server never got. If the server also moved
    // on since then, keep its copy in History before replacing it.
    if (server && local.serverAt && local.serverAt !== remote.updated_at) {
      doc = next;
      await api.saveVersion(id, payload(server));
      note('Restored newer writing from this browser. The other copy is in History.', { sticky: true });
    } else note('Restored unsaved writing from this browser.');
    show(next, clean(local), server);
    changed();
    return;
  }
  show(next, server, server);
}

async function openPost(filename) {
  await leave();
  const post = await api.post(filename);
  const live = clean(post);
  const linked = drafts.find(d => d.source_post_filename === filename);
  if (linked) {
    await openDraft(linked.draft_id, { leaving: false });
    doc.source = filename; doc.sourceDate = live.date;
    if (keyOf(fields()) !== keyOf(live)) {
      note('This has edits that aren’t on the site yet.', { sticky: true, actions: [{ label: 'Go back to the published version', run: () => guard(async () => {
        await save({ version: true });
        setFields(live); changed(); note('');
      }) }] });
    }
    renderLibrary();
    return;
  }
  show({ ...blank(), source: filename, sourceDate: live.date }, live, live);
}

async function removeDraft(d) {
  if (!await ask(`Delete “${d.title || 'Untitled'}”?`, 'The draft and its history will be gone for good.', 'Delete draft')) return;
  const current = d.draft_id === doc.id;
  if (current) clearTimeout(saveTimer);
  while (saving) await saving;
  await api.deleteDraft(d.draft_id).catch(err => { if (err.status !== 404) throw err; });
  store.del(LOCAL + d.draft_id);
  drafts = drafts.filter(x => x.draft_id !== d.draft_id);
  if (current) show(blank(), { title: '', date: today(), body: '' });
  renderLibrary();
}
async function removePost(p) {
  if (!await ask(`Delete “${p.title}” from the site?`, 'The page comes down when the site rebuilds, in about a minute.', 'Delete post')) return;
  await api.deletePost(p.filename);
  posts = posts.filter(x => x.filename !== p.filename);
  // Keep the words: a linked draft becomes an ordinary draft.
  if (doc.source === p.filename) { doc.source = ''; doc.sourceDate = ''; savedKey = ''; await save(); }
  await refreshLibrary();
  note('Post deleted.');
}

/* ------------------------------------------------------------ Dialogs --- */

function ask(title, text, action) {
  const d = $('#dialog-ask');
  d.querySelector('h2').textContent = title;
  d.querySelector('p').textContent = text;
  d.querySelector('[value=ok]').textContent = action;
  d.returnValue = '';
  d.showModal();
  return new Promise(ok => d.addEventListener('close', () => ok(d.returnValue === 'ok'), { once: true }));
}

function publicPath(date, filename) { return `${base}${date.replace(/-/g, '/')}/${filename.replace(/^\d{4}-\d{2}-\d{2}-/, '').replace(/\.md$/, '')}.html`; }

function openPublish() {
  const f = fields();
  if (!f.title) { note('Give the post a title first.', { kind: 'error' }); titleEl.focus(); return; }
  if (!f.body.trim()) { note('There’s nothing to publish yet.', { kind: 'error' }); view.focus(); return; }
  const d = $('#dialog-publish'), slug = d.querySelector('[name=slug]'), date = d.querySelector('[name=date]');
  d.querySelector('h2').textContent = doc.source ? 'Update this post?' : 'Publish this post?';
  d.querySelector('[data-confirm]').textContent = doc.source ? 'Update post' : 'Publish';
  date.value = f.date;
  slug.value = doc.source ? doc.source.replace(/^\d{4}-\d{2}-\d{2}-/, '').replace(/\.md$/, '') : slugify(f.title);
  slug.readOnly = !!doc.source;
  const preview = () => {
    d.querySelector('[data-url]').textContent = location.host + publicPath(date.value || f.date, `${date.value}-${slug.value}.md`);
    const moved = doc.source && doc.sourceDate && date.value !== doc.sourceDate;
    const clash = !doc.source && posts.some(p => p.filename === `${date.value}-${slugify(slug.value)}.md`);
    const w = d.querySelector('[data-warn]');
    w.textContent = moved ? 'Changing the date changes the address, so existing links to this post will break.' : clash ? 'A post with this address already exists. Choose another.' : '';
    d.querySelector('[data-confirm]').disabled = clash || !date.value || !slug.value.trim();
  };
  slug.oninput = date.oninput = preview;
  preview();
  d.showModal();
}

async function publish(ev) {
  ev.preventDefault();
  const d = $('#dialog-publish'), button = d.querySelector('[data-confirm]'), warn = d.querySelector('[data-warn]');
  const target = doc;
  dateEl.value = d.querySelector('[name=date]').value;
  const f = fields();
  const filename = doc.source || `${f.date}-${slugify(d.querySelector('[name=slug]').value)}.md`;
  const update = !!doc.source;
  button.disabled = true; button.textContent = update ? 'Updating…' : 'Publishing…';
  try {
    await save({ version: true });
    const post = await api.publish({ title: f.title, date: f.date, body: toPublished(f.body), filename, source_draft_id: doc.id });
    if (target === doc) {
      doc.source = post.filename; doc.sourceDate = post.date; doc.serverAt = new Date().toISOString();
      // Publishing stores the published wording as the draft. Show the same text.
      const typedSince = keyOf(fields()) !== keyOf(f);
      savedKey = versionKey = keyOf({ title: post.title, date: post.date, body: post.body });
      if (!typedSince && post.body !== view.state.doc.toString()) {
        loading = true;
        view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: post.body } });
        loading = false;
      }
      keepLocal();
      if (typedSince) changed(); else status(`Saved ${clock(doc.serverAt)}`);
    }
    posts = [{ filename: post.filename, title: post.title, date: post.date }, ...posts.filter(p => p.filename !== post.filename)]
      .sort((a, b) => (b.date + b.filename).localeCompare(a.date + a.filename));
    drafts = drafts.map(x => (x.draft_id === target.id ? { ...x, source_post_filename: post.filename } : x));
    renderLibrary();
    d.close();
    const url = publicPath(post.date, post.filename);
    if (update) note('Updated. The site rebuilds in about a minute.', { sticky: true, actions: [{ label: 'View post', href: url }] });
    else { note('Published. The site is rebuilding, usually about a minute…', { sticky: true }); waitForLive(url); }
  } catch (err) {
    if (err instanceof AuthError) { d.close(); failed(err); } else warn.textContent = `Not published. ${err.message}`;
  } finally {
    button.disabled = false; button.textContent = update ? 'Update post' : 'Publish';
  }
}
async function waitForLive(url) {
  for (let i = 0; i < 30; i += 1) {
    await new Promise(r => setTimeout(r, 10000));
    const r = await fetch(url, { cache: 'no-store' }).catch(() => null);
    if (r && r.ok) return note('Your post is live.', { sticky: true, actions: [{ label: 'View post', href: url }] });
  }
  note('The post is on GitHub, but the page isn’t up yet. Check the repository’s Pages build.', { kind: 'error', sticky: true });
}

async function share() {
  const f = fields();
  if (isEmpty(f)) return note('Write something to share first.', { kind: 'error' });
  const url = await api.share({ title: f.title || 'Untitled', date: f.date, body: toShared(f.body, cfg.site) });
  const d = $('#dialog-share'), input = d.querySelector('input');
  input.value = url;
  d.querySelector('[data-copied]').textContent = '';
  d.showModal(); input.select();
}

async function openHistory() {
  await save({ version: true });
  const d = $('#dialog-history'), list = d.querySelector('ul');
  const versions = await api.versions(doc.id).catch(err => { if (err.status === 404) return []; throw err; });
  list.replaceChildren(...versions.map(v => {
    const li = document.createElement('li'), b = document.createElement('button');
    b.type = 'button'; b.className = 'lib-open';
    const t = document.createElement('span'); t.textContent = stamp(v.saved_at);
    const m = document.createElement('small'); m.textContent = v.title || 'Untitled';
    b.append(t, m);
    b.onclick = () => guard(async () => {
      const old = clean(await api.version(doc.id, v.autosave_id));
      d.close(); setFields(old); changed();
      note(`Restored the version from ${stamp(v.saved_at)}. What you had before is still in History.`);
    });
    li.append(b);
    return li;
  }));
  d.querySelector('[data-empty]').hidden = versions.length > 0;
  d.showModal();
}

function showSignIn(message = '') {
  const d = $('#dialog-signin');
  d.querySelector('[data-error]').textContent = message;
  if (!d.open) d.showModal();
  d.querySelector('input[type=password]').focus();
}

/* ------------------------------------------------------------- Images --- */

async function shrink(file) {
  if (file.type === 'image/svg+xml') throw new Error('SVG files can’t be uploaded here. Export it as a PNG.');
  if (file.type === 'image/gif') return file;
  const bmp = await createImageBitmap(file, { imageOrientation: 'from-image' }).catch(() => { throw new Error('That image format can’t be read here. Try a PNG or JPEG.'); });
  const scale = Math.min(1, 1800 / bmp.width);
  if (scale === 1 && file.size < 500e3 && /png|jpeg|webp/.test(file.type)) return file;
  const c = document.createElement('canvas');
  c.width = Math.round(bmp.width * scale); c.height = Math.round(bmp.height * scale);
  const g = c.getContext('2d');
  const out = type => new Promise(ok => c.toBlob(ok, type, 0.88));
  g.drawImage(bmp, 0, 0, c.width, c.height);
  let blob = await out('image/webp');
  if (blob.type !== 'image/webp') {           // Safari can't write WebP
    g.globalCompositeOperation = 'destination-over'; g.fillStyle = '#fff'; g.fillRect(0, 0, c.width, c.height);
    blob = await out('image/jpeg');
  }
  return blob;
}
async function addImage(file) {
  const alt = file.name.replace(/\.[^.]+$/, '').replace(/[-_[\]()]+/g, ' ').replace(/^image$/i, '').trim();
  const holder = `![Uploading ${alt || 'image'} ${Math.random().toString(36).slice(2, 6)}]()`;
  const target = doc;
  cmd.insertBlock(view, holder + '\n\n', holder.length + 2);
  const swap = text => {
    if (target !== doc) return;
    const at = view.state.doc.toString().indexOf(holder);
    if (at >= 0) view.dispatch({ changes: { from: at, to: at + holder.length, insert: text }, userEvent: 'input' });
  };
  try {
    const blob = await shrink(file);
    if (blob.size > 6e6) throw new Error('That file is over 6 MB.');
    const data = await new Promise((ok, no) => { const r = new FileReader(); r.onload = () => ok(r.result.split(',')[1]); r.onerror = no; r.readAsDataURL(blob); });
    // Go by the bytes: files are often named with the wrong extension.
    const ext = data.startsWith('iVBOR') ? 'png' : data.startsWith('/9j/') ? 'jpg' : data.startsWith('UklG') ? 'webp' : data.startsWith('R0lG') ? 'gif' : '';
    if (!ext) throw new Error('That image format can’t be uploaded. Try a PNG or JPEG.');
    const name = `${today()}-${slugify(alt || 'image').slice(0, 40)}-${Math.random().toString(36).slice(2, 6)}.${ext}`;
    const path = await api.uploadImage({ filename: name, content_base64: data });
    localImages.set(path, URL.createObjectURL(blob));
    swap(`![${alt}](${path})`);
  } catch (err) {
    swap('');
    if (err.status === 404) note('Image upload needs the updated draft API. Deploy it with “fly deploy”, or insert an image by address: ![description](https://…)', { kind: 'error', sticky: true });
    else failed(err);
  }
}
const imagesIn = data => [...(data?.files || [])].filter(f => f.type.startsWith('image/'));

/* ------------------------------------------------------------- Editor --- */

const td = new TurndownService({ headingStyle: 'atx', bulletListMarker: '-', codeBlockStyle: 'fenced', emDelimiter: '*', hr: '---' });
td.remove(['style', 'script', 'title', 'meta']);
// Google Docs wraps everything in a "bold" tag and marks real bold with styles.
td.addRule('docs-wrapper', { filter: n => n.nodeName === 'B' && /font-weight:\s*normal/.test(n.getAttribute('style') || ''), replacement: c => c });
td.addRule('styled-span', {
  filter: n => n.nodeName === 'SPAN' && /font-weight:\s*(bold|[6-9]00)|font-style:\s*italic/.test(n.getAttribute('style') || ''),
  replacement(c, n) {
    const s = n.getAttribute('style'), m = /^(\s*)([\s\S]*?)(\s*)$/.exec(c);
    if (!m[2] || /^H\d$/.test(n.parentNode?.nodeName)) return c;
    const w = (/font-weight:\s*(bold|[6-9]00)/.test(s) ? '**' : '') + (/font-style:\s*italic/.test(s) ? '*' : '');
    return m[1] + w + m[2] + [...w].reverse().join('') + m[3];
  },
});

function onPaste(ev, v) {
  const data = ev.clipboardData, text = data.getData('text/plain'), html = data.getData('text/html');
  const files = imagesIn(data);
  if (files.length && !text.trim()) { ev.preventDefault(); files.forEach(addImage); return true; }
  const { main } = v.state.selection;
  if (/^https?:\/\/\S+$/.test(text.trim()) && !main.empty && !v.state.sliceDoc(main.from, main.to).includes('\n')) {
    ev.preventDefault();
    const label = v.state.sliceDoc(main.from, main.to), insert = `[${label}](${text.trim()})`;
    v.dispatch({ changes: { from: main.from, to: main.to, insert }, selection: { anchor: main.from + insert.length }, userEvent: 'input.paste' });
    return true;
  }
  if (html && /<(p|h[1-6]|ul|ol|a|strong|em|b|i|blockquote)\b/i.test(html) && !/vscode|<pre|data-pm-slice/i.test(html) && !/(^|\n)(#{1,6} |```|\$\$)/.test(text)) {
    const md = td.turndown(html).replace(/\u00a0/g, ' ').replace(/^(\s*)-\s{2,}/gm, '$1- ').trim();
    if (md) { ev.preventDefault(); v.dispatch(v.state.replaceSelection(md), { scrollIntoView: true, userEvent: 'input.paste' }); return true; }
  }
  return false;
}

const link = v => {
  const { main } = v.state.selection, label = v.state.sliceDoc(main.from, main.to);
  const d = $('#dialog-link'), url = d.querySelector('[name=url]'), text = d.querySelector('[name=text]');
  url.value = ''; text.value = label; d.returnValue = '';
  d.showModal(); (label ? url : text).focus();
  d.addEventListener('close', () => {
    if (d.returnValue === 'ok' && url.value.trim()) {
      let href = url.value.trim();
      if (/^[\w-]+(\.[\w-]+)+(\/|$)/.test(href)) href = 'https://' + href;
      const insert = `[${text.value.trim() || href}](${href.replace(/\)/g, '%29').replace(/ /g, '%20')})`;
      v.dispatch({ changes: { from: main.from, to: main.to, insert }, selection: { anchor: main.from + insert.length }, userEvent: 'input' });
    }
    v.focus();
  }, { once: true });
  return true;
};
const pickImage = () => { $('#image-file').click(); return true; };
const code = v => {
  const { main } = v.state.selection, l = v.state.doc.lineAt(main.from);
  return !l.text.trim() || main.to > l.to ? cmd.codeBlock(v) : cmd.wrap('`')(v);
};

const actions = {
  bold: cmd.wrap('**'), italic: cmd.wrap('*'), h2: cmd.block('h2'), h3: cmd.block('h3'), quote: cmd.block('quote'),
  ul: cmd.block('ul'), ol: cmd.block('ol'), link, math: cmd.math, code, image: pickImage, note: cmd.sidenote,
};

const slash = [
  ['Heading', 'h2', '## '], ['Subheading', 'h3', '### '], ['Bulleted list', 'ul', '- '], ['Numbered list', 'ol', '1. '],
  ['Quote', 'quote', '> '], ['Equation', cmd.mathBlock, '$$'], ['Code block', cmd.codeBlock, '```'],
  ['Image', pickImage, 'upload'], ['Sidenote', cmd.sidenote, 'margin note'], ['Divider', cmd.rule, '---'],
].map(([label, run, detail]) => ({
  label: '/' + label.toLowerCase(), displayLabel: label, detail,
  apply(v, _c, from, to) { v.dispatch({ changes: { from, to } }); (typeof run === 'string' ? actions[run] : run)(v); },
}));
const slashMenu = ctx => {
  const m = ctx.matchBefore(/^\s*\/[\w ]*$/);
  return m ? { from: m.from + m.text.indexOf('/'), options: slash, validFor: /^\/[\w ]*$/ } : null;
};

const listTab = dir => v => {
  const l = v.state.doc.lineAt(v.state.selection.main.head);
  return /^\s*([-*+]|\d+[.)]) /.test(l.text) ? (dir > 0 ? indentMore : indentLess)(v) : false;
};
const saveNow = () => { guard(async () => { if (await save({ version: true })) status(`Saved ${clock(Date.now())}`); }); return true; };

const editable = new Compartment();
const lockdown = () => (reading ? [EditorState.readOnly.of(true), EditorView.editable.of(false)] : []);

function makeState(text) {
  return EditorState.create({
    doc: text,
    extensions: [
      history(), drawSelection(), dropCursor(), EditorView.lineWrapping,
      EditorView.contentAttributes.of({ 'aria-label': 'Post', spellcheck: 'true', autocapitalize: 'sentences', autocorrect: 'on' }),
      placeholder('Start writing, or type / for headings, equations, images and notes'),
      editable.of(lockdown()),
      markdown({ base: markdownLanguage, addKeymap: false }),
      syntaxHighlighting(HighlightStyle.define([{ tag: tags.escape, color: 'inherit' }])),
      liveMarkdown({ repo: cfg.repo ? `https://raw.githubusercontent.com/${cfg.repo}/${cfg.branch}` : '' }),
      autocompletion({ override: [slashMenu], icons: false }),
      keymap.of([
        ...completionKeymap,
        { key: 'Mod-b', run: actions.bold }, { key: 'Mod-i', run: actions.italic }, { key: 'Mod-k', run: link },
        { key: 'Mod-e', run: code }, { key: 'Mod-Alt-1', run: actions.h2 }, { key: 'Mod-Alt-2', run: actions.h3 },
        { key: 'Mod-Shift-7', run: actions.ol }, { key: 'Mod-Shift-8', run: actions.ul }, { key: 'Mod-Shift-9', run: actions.quote },
        { key: 'Tab', run: listTab(1), shift: listTab(-1) },
        { key: 'ArrowUp', run: v => { const h = v.state.selection.main; if (!h.empty || h.head > v.state.doc.line(1).to || v.moveVertically(h, false).head !== h.head && v.coordsAtPos(h.head)?.top > (v.coordsAtPos(0)?.bottom ?? 0)) return false; titleEl.focus(); return true; } },
        { key: 'Enter', run: cmd.leaveNote },
        ...markdownKeymap, ...historyKeymap, ...defaultKeymap,
      ]),
      EditorView.domEventHandlers({
        paste: onPaste,
        drop(ev, v) {
          const files = imagesIn(ev.dataTransfer);
          if (!files.length) return false;
          ev.preventDefault();
          const pos = v.posAtCoords({ x: ev.clientX, y: ev.clientY });
          if (pos != null) v.dispatch({ selection: { anchor: pos } });
          files.forEach(addImage);
          return true;
        },
        click(ev, v) {   // Cmd/Ctrl-click, or a plain click in preview, follows a link
          const a = ev.target.closest('.cm-a');
          if (!a || !(ev.metaKey || ev.ctrlKey || reading)) return false;
          const pos = v.posAtDOM(a), l = v.state.doc.lineAt(pos), re = /\]\((https?:[^)\s]+)\)|href=["'](https?:[^"']+)["']|(https?:\/\/[^\s)<>]+)/g;
          let m;
          while ((m = re.exec(l.text))) if (l.from + re.lastIndex >= pos) { window.open(m[1] || m[2] || m[3], '_blank', 'noopener'); return true; }
          return false;
        },
      }),
      EditorView.updateListener.of(u => { if (u.docChanged) changed(); }),
    ],
  });
}

function setReadingMode(on) {
  reading = on;
  view.dispatch({ effects: [setReading.of(on), editable.reconfigure(lockdown())] });
  root.classList.toggle('is-reading', on);
  titleEl.readOnly = on;
  const b = $('[data-preview]');
  b.textContent = on ? 'Keep writing' : 'Preview';
  b.setAttribute('aria-pressed', String(on));
  if (!on) view.focus();
}

/* -------------------------------------------------------------- Wiring --- */

async function start() {
  await refreshLibrary();
  // Bring over anything the previous editor left in this browser.
  const old = store.get(LEGACY);
  if (old?.draftId && (old.body || old.title) && !store.get(LOCAL + old.draftId)) {
    const known = drafts.find(d => d.draft_id === old.draftId);
    if (!known || new Date(old.savedAt) > new Date(known.updated_at)) {
      store.set(LOCAL + old.draftId, { title: old.title || '', date: old.date || today(), body: old.body || '', source: old.sourcePostFilename || '', serverAt: known?.updated_at || '', at: Date.parse(old.savedAt) });
    }
  }
  store.del(LEGACY);
  const q = new URLSearchParams(location.search), last = store.get(LAST);
  if (location.search) window.history.replaceState(null, '', location.pathname);
  root.hidden = false;
  if (q.get('post')) await openPost(q.get('post'));
  else if (q.has('new')) { show(blank(), { title: '', date: today(), body: '' }); titleEl.focus(); }
  else if (last && (drafts.some(d => d.draft_id === last) || store.get(LOCAL + last))) await openDraft(last, { leaving: false });
  else titleEl.focus();
}

view = new EditorView({ state: makeState(''), parent: $('[data-body]') });
dateEl.value = today();
growTitle(); renderLibrary(); countWords();

root.querySelectorAll('[data-act]').forEach(b => {
  b.addEventListener('mousedown', e => e.preventDefault());
  b.addEventListener('click', () => { if (!reading) actions[b.dataset.act](view); });
});
$('#image-file').addEventListener('change', e => { [...e.target.files].forEach(addImage); e.target.value = ''; });
titleEl.addEventListener('input', () => { growTitle(); changed(); });
titleEl.addEventListener('keydown', e => {
  if (e.isComposing) return;
  if (e.key === 'Enter' || (e.key === 'ArrowDown' && titleEl.selectionStart === titleEl.value.length)) {
    e.preventDefault(); view.dispatch({ selection: { anchor: 0 } }); view.focus();
  }
});
dateEl.addEventListener('change', changed);
$('[data-new]').addEventListener('click', () => guard(newPost));
$('[data-publish]').addEventListener('click', openPublish);
$('#dialog-publish form').addEventListener('submit', publish);
$('[data-preview]').addEventListener('click', () => setReadingMode(!reading));
$('[data-share]').addEventListener('click', () => guard(share));
$('[data-history]').addEventListener('click', () => guard(openHistory));
$('[data-signout]').addEventListener('click', () => guard(async () => { await leave(); api.signOut(); location.href = base + 'blog/'; }));
$('[data-copy]').addEventListener('click', async () => {
  const i = $('#dialog-share input'); i.select();
  const ok = await navigator.clipboard?.writeText(i.value).then(() => true, () => false);
  $('[data-copied]').textContent = ok ? 'Copied.' : 'Press ⌘C to copy.';
});
root.querySelectorAll('[data-close]').forEach(b => b.addEventListener('click', () => b.closest('dialog').close()));

let started = false;
$('#dialog-signin form').addEventListener('submit', async e => {
  e.preventDefault();
  const d = $('#dialog-signin'), input = d.querySelector('input[type=password]'), err = d.querySelector('[data-error]'), b = d.querySelector('[type=submit]');
  b.disabled = true; b.textContent = 'Signing in…'; err.textContent = '';
  try {
    await api.signIn(input.value);
    input.value = '';
    if (started) { d.close(); await save(); await refreshLibrary(); } else { await start(); started = true; d.close(); if (!titleEl.value) titleEl.focus(); }
  } catch (x) {
    err.textContent = x.status === 401 ? 'That passphrase didn’t work.' : x.status === 429 ? 'Too many tries. Wait a few minutes.' : x.message;
  } finally { b.disabled = false; b.textContent = 'Sign in'; }
});
$('#dialog-signin').addEventListener('cancel', e => { if (!started) { e.preventDefault(); location.href = base + 'blog/'; } });

document.addEventListener('keydown', e => {
  if (!(e.metaKey || e.ctrlKey) || e.altKey || document.querySelector('dialog[open]')) return;
  if (e.key.toLowerCase() === 's') { e.preventDefault(); saveNow(); }
  if (e.key === 'Enter') { e.preventDefault(); setReadingMode(!reading); }
}, true);
window.addEventListener('pagehide', keepLocal);
window.addEventListener('resize', growTitle);
document.fonts?.ready.then(growTitle);
document.addEventListener('visibilitychange', () => { if (document.hidden && started) { keepLocal(); save(); } });
window.addEventListener('online', () => { if (started) save(); });

if (api.signedIn) start().then(() => { started = true; }).catch(err => {
  root.hidden = false;
  if (!(err instanceof AuthError)) { started = true; status('Offline. Writing is kept in this browser', 'warn'); }
  err instanceof AuthError ? showSignIn('') : failed(err);
});
else { root.hidden = false; showSignIn(); }
