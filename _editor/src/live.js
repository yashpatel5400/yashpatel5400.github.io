// Live view: Markdown shown as it will be published. The syntax for a piece of
// text appears only while the cursor is on it. The document itself is always
// the untouched Markdown source.

import { StateField, StateEffect } from '@codemirror/state';
import { EditorView, Decoration, WidgetType, ViewPlugin } from '@codemirror/view';
import { syntaxTree, ensureSyntaxTree } from '@codemirror/language';
import { codeRanges, mathRanges, footnotes } from './syntax.js';

export const setReading = StateEffect.define();   // true: hide all syntax (preview)
const setFocused = StateEffect.define();
const refresh = StateEffect.define();

let katexReady = null;
let base = '/';
export function configureLive(options) { base = options.base; }

/** KaTeX is shared with the published site; fetch it once a formula appears. */
function loadKatex(view) {
  if (window.katex) return;
  if (!katexReady) {
    const css = document.createElement('link');
    css.rel = 'stylesheet';
    css.href = base + 'static/katex/katex.min.css';
    document.head.append(css);
    katexReady = new Promise((ok, fail) => {
      const s = document.createElement('script');
      s.src = base + 'static/katex/katex.min.js';
      s.onload = ok; s.onerror = fail;
      document.head.append(s);
    });
  }
  katexReady.then(() => view.dispatch({ effects: refresh.of(null) })).catch(() => {});
}

class MathWidget extends WidgetType {
  constructor(tex, display) { super(); this.tex = tex; this.display = display; this.ready = !!window.katex; }
  eq(o) { return o.tex === this.tex && o.display === this.display && o.ready === this.ready; }
  toDOM(view) {
    const el = document.createElement(this.display ? 'div' : 'span');
    el.className = this.display ? 'cm-math cm-math-display' : 'cm-math';
    if (!window.katex) { el.textContent = this.tex; loadKatex(view); return el; }
    try {
      window.katex.render(this.tex, el, { displayMode: this.display, throwOnError: true });
    } catch (err) {
      el.classList.add('cm-math-error');
      el.textContent = String(err.message || err).replace(/^KaTeX parse error:\s*/, '');
    }
    return el;
  }
  ignoreEvent() { return false; }
}

export const localImages = new Map();   // published path -> blob URL, until the site rebuilds

class ImageWidget extends WidgetType {
  constructor(src, alt, repo) { super(); this.src = src; this.alt = alt; this.repo = repo; }
  eq(o) { return o.src === this.src && o.alt === this.alt; }
  toDOM(view) {
    const wrap = document.createElement('span');
    wrap.className = 'cm-image';
    if (!this.src) { wrap.textContent = this.alt || 'Image'; wrap.classList.add('is-pending'); return wrap; }
    const img = document.createElement('img');
    img.alt = this.alt;
    img.src = localImages.get(this.src) || this.src;
    img.onload = () => view.requestMeasure();
    img.onerror = () => {
      const raw = this.repo && this.src.startsWith('/') && this.repo + this.src;
      if (raw && img.src !== raw) { img.src = raw; return; }
      wrap.textContent = 'Image not found: ' + this.src;
      wrap.classList.add('is-pending');
      view.requestMeasure();
    };
    wrap.append(img);
    return wrap;
  }
  ignoreEvent() { return false; }
}

class TextWidget extends WidgetType {
  constructor(text, cls) { super(); this.text = text; this.cls = cls; }
  eq(o) { return o.text === this.text && o.cls === this.cls; }
  toDOM() {
    const el = document.createElement('span');
    el.className = this.cls;
    el.textContent = this.text;
    return el;
  }
  ignoreEvent() { return false; }
}

const hide = Decoration.replace({});
const mark = cls => Decoration.mark({ class: cls });
const line = cls => Decoration.line({ class: cls });
const M = {
  strong: mark('cm-b'), em: mark('cm-i'), strike: mark('cm-s'), code: mark('cm-code'),
  link: mark('cm-a'), sup: mark('cm-sup'), sub: mark('cm-sub'), dim: mark('cm-dim'), u: mark('cm-u'),
};
const TAGS = { a: M.link, sup: M.sup, sub: M.sub, b: M.strong, strong: M.strong, i: M.em, em: M.em, u: M.u };
const LIQUID_URL = /^\{\{\s*["']([^"']+)["']\s*\|[^}]*\}\}$/;

function build(state, mode, repo) {
  const doc = state.doc, text = doc.toString(), deco = [];
  const revealAll = mode.focused && !mode.reading;
  const touches = (from, to) => revealAll && state.selection.ranges.some(r => r.from <= to && r.to >= from);
  const lineActive = pos => { const l = doc.lineAt(pos); return touches(l.from, l.to); };
  const add = (from, to, d) => { if (to > from) deco.push(d.range(from, to)); };
  const addLines = (from, to, cls) => {
    for (let p = from; p <= to;) { const l = doc.lineAt(p); deco.push(line(cls).range(l.from)); p = l.to + 1; }
  };

  const code = codeRanges(text);
  const claimed = [];
  const isClaimed = (a, b) => claimed.some(([f, t]) => a < t && b > f);

  for (const m of mathRanges(text, code)) {
    claimed.push([m.from, m.to]);
    const active = touches(m.from, m.to);
    if (m.display) {
      const first = doc.lineAt(m.from), last = doc.lineAt(m.to);
      if (active) {
        addLines(first.from, last.from, 'cm-l-tex');
        deco.push(Decoration.widget({ widget: new MathWidget(m.tex, true), block: true, side: 1 }).range(last.to));
      } else {
        deco.push(Decoration.replace({ widget: new MathWidget(m.tex, true), block: true }).range(first.from, last.to));
      }
    } else if (active) add(m.from, m.to, M.code);
    else deco.push(Decoration.replace({ widget: new MathWidget(m.tex, false) }).range(m.from, m.to));
  }

  const notes = footnotes(text, code);
  for (const r of notes.refs) {
    if (isClaimed(r.from, r.to)) continue;
    claimed.push([r.from, r.to]);
    if (touches(r.from, r.to)) add(r.from, r.to, M.link);
    else deco.push(Decoration.replace({ widget: new TextWidget(String(r.n), 'cm-ref') }).range(r.from, r.to));
  }
  for (const d of notes.defs) {
    claimed.push([d.from, d.to]);
    deco.push(line('cm-l-note').range(d.from));
    if (touches(d.from, d.to)) add(d.from, d.to, M.dim);
    else deco.push(Decoration.replace({ widget: new TextWidget(String(notes.numbers.get(d.id) || '•'), 'cm-note-n') }).range(d.from, d.to));
  }

  // Links whose address is a Jekyll expression: [text]({{ "/path" | relative_url }})
  const liquid = /\[([^\]\n]+)\]\((\{\{[^}\n]*\}\})\)/g;
  let lm;
  while ((lm = liquid.exec(text))) {
    const from = lm.index, to = from + lm[0].length, end = from + 1 + lm[1].length;
    if (isClaimed(from, to) || code.some(([f, t]) => from < t && to > f)) continue;
    claimed.push([from, to]);
    add(from + 1, end, M.link);
    if (!touches(from, to)) { add(from, from + 1, hide); add(end, to, hide); } else add(end, to, M.dim);
  }

  const openTags = [];
  const tree = ensureSyntaxTree(state, doc.length, 120) || syntaxTree(state);
  tree.iterate({
    enter(node) {
      const { name, from, to } = node;
      if (isClaimed(from, to) && !/^(Document|Paragraph|ATXHeading|SetextHeading|Blockquote|BulletList|OrderedList|ListItem|Table|Emphasis|StrongEmphasis)/.test(name)) return false;

      const head = /^(?:ATX|Setext)Heading(\d)$/.exec(name);
      if (head) { addLines(from, from, 'cm-l-h cm-l-h' + head[1]); return; }
      switch (name) {
        case 'HeaderMark':
          if (lineActive(from)) add(from, to, M.dim);
          else add(from, text[to] === ' ' ? to + 1 : to, hide);
          return;
        case 'StrongEmphasis': add(from, to, M.strong); return;
        case 'Emphasis': add(from, to, M.em); return;
        case 'Strikethrough': add(from, to, M.strike); return;
        case 'InlineCode': add(from, to, M.code); return;
        case 'EmphasisMark': case 'StrikethroughMark': case 'CodeMark': {
          const p = node.node.parent;
          if (p && p.name === 'FencedCode') return;
          if (p && touches(p.from, p.to)) add(from, to, M.dim); else add(from, to, hide);
          return;
        }
        case 'FencedCode': {
          addLines(from, to, 'cm-l-code');
          deco.push(line('cm-l-code-first').range(doc.lineAt(from).from));
          deco.push(line('cm-l-code-last').range(doc.lineAt(to).from));
          const active = touches(from, to), a = doc.lineAt(from), z = doc.lineAt(to);
          add(a.from, a.to, active ? M.dim : hide);
          if (z.from > a.from && /^\s*(`{3,}|~{3,})\s*$/.test(z.text)) add(z.from, z.to, active ? M.dim : hide);
          return false;
        }
        case 'CodeBlock': addLines(from, to, 'cm-l-code'); return false;
        case 'Blockquote': addLines(from, to, 'cm-l-quote'); deco.push(line('cm-l-quote-first').range(doc.lineAt(from).from)); return;
        case 'QuoteMark':
          if (lineActive(from)) add(from, to, M.dim); else add(from, text[to] === ' ' ? to + 1 : to, hide);
          return;
        case 'ListItem': {
          const l = doc.lineAt(from), depth = Math.min(4, Math.floor((from - l.from) / 2));
          deco.push(line('cm-l-li cm-l-li' + depth).range(l.from));
          if (depth) add(l.from, from, hide);
          return;
        }
        case 'ListMark': {
          const bullet = /^[-*+]$/.test(text.slice(from, to));
          if (bullet && !touches(from, to)) deco.push(Decoration.replace({ widget: new TextWidget('•', 'cm-bullet') }).range(from, to));
          else add(from, to, mark('cm-bullet'));
          return;
        }
        case 'HorizontalRule':
          if (!lineActive(from)) deco.push(Decoration.replace({ widget: new TextWidget('', 'cm-hr') }).range(from, to));
          return;
        case 'Image': {
          if (touches(from, to)) { add(from, to, M.dim); return false; }
          const m = /^!\[([^\]]*)\]\(\s*<?([^\s)>]*)/.exec(text.slice(from, to));
          if (m) {
            const lq = LIQUID_URL.exec(m[2]);
            deco.push(Decoration.replace({ widget: new ImageWidget(lq ? lq[1] : m[2], m[1], repo) }).range(from, to));
          }
          return false;
        }
        case 'Link': {
          const n = node.node, close = n.getChildren('LinkMark')[1];
          if (!n.getChild('URL') || !close) return;
          add(from + 1, close.from, M.link);
          if (touches(from, to)) add(close.from, to, M.dim);
          else { add(from, from + 1, hide); add(close.from, to, hide); }
          return;
        }
        case 'URL': if (node.node.parent && node.node.parent.name !== 'Link') add(from, to, M.link); return;
        case 'HTMLBlock': case 'CommentBlock': addLines(from, to, 'cm-l-html'); return false;
        case 'HTMLTag': {
          const m = /^<(\/?)([a-z]+)\b/i.exec(text.slice(from, to));
          if (!m) return;
          const tag = m[2].toLowerCase();
          if (!TAGS[tag]) { add(from, to, M.dim); return; }
          if (!m[1]) { openTags.push({ tag, from, to }); return; }
          const i = openTags.map(t => t.tag).lastIndexOf(tag);
          if (i < 0) return;
          const o = openTags.splice(i)[0];
          add(o.to, from, TAGS[tag]);
          const d = touches(o.from, to) ? M.dim : hide;
          add(o.from, o.to, d); add(from, to, d);
          return;
        }
      }
    },
  });
  return Decoration.set(deco, true);
}

export function liveMarkdown({ repo }) {
  const field = StateField.define({
    create: s => { const mode = { focused: false, reading: false }; return { mode, tree: syntaxTree(s), deco: build(s, mode, repo) }; },
    update(value, tr) {
      let mode = value.mode, dirty = tr.docChanged || !!tr.selection;
      for (const e of tr.effects) {
        if (e.is(setReading)) { mode = { ...mode, reading: e.value }; dirty = true; }
        if (e.is(setFocused)) { mode = { ...mode, focused: e.value }; dirty = true; }
        if (e.is(refresh)) dirty = true;
      }
      const tree = syntaxTree(tr.state);
      if (!dirty && tree === value.tree) return value;
      return { mode, tree, deco: build(tr.state, mode, repo) };
    },
    provide: f => EditorView.decorations.from(f, v => v.deco),
  });
  const focus = ViewPlugin.fromClass(class {
    constructor(view) { this.view = view; }
    update(u) {
      if (!u.focusChanged) return;
      const has = u.view.hasFocus;
      setTimeout(() => this.view.dispatch({ effects: setFocused.of(has) }), 0);
    }
  });
  return [field, focus];
}
