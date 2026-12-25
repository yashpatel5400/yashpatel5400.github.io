// Formatting commands used by the toolbar, shortcuts and the "/" menu.

import { EditorSelection } from '@codemirror/state';
import { footnotes } from './syntax.js';

const ed = fn => view => {
  if (view.state.readOnly) return false;
  fn(view);
  view.focus();
  return true;
};

/** Wrap or unwrap the selection (or the word at the cursor). */
export const wrap = (open, close = open) => ed(view => {
  const { state } = view;
  view.dispatch(state.changeByRange(range => {
    let { from, to } = range;
    if (range.empty) { const w = state.wordAt(from); if (w) ({ from, to } = w); }
    const before = state.sliceDoc(from - open.length, from), after = state.sliceDoc(to, to + close.length);
    // "*" must not mistake one half of "**" for its own marker.
    const single = open === '*' && state.sliceDoc(from - 2, from) === '**' && state.sliceDoc(from - 3, from) !== '***';
    if (before === open && after === close && !single) {
      return {
        changes: [{ from: from - open.length, to: from }, { from: to, to: to + close.length }],
        range: EditorSelection.range(from - open.length, to - open.length),
      };
    }
    const cursorOnly = range.empty;
    return {
      changes: [{ from, insert: open }, { from: to, insert: close }],
      range: cursorOnly ? EditorSelection.cursor(range.from + open.length)
                        : EditorSelection.range(from + open.length, to + open.length),
    };
  }), { userEvent: 'input', scrollIntoView: true });
});

function selectedLines(state) {
  const { from, to } = state.selection.main, out = [];
  for (let p = from; ;) { const l = state.doc.lineAt(p); out.push(l); if (l.to >= to) break; p = l.to + 1; }
  return out;
}

const PREFIX = /^(\s*)(#{1,6} +|> ?|[-*+] +|\d+[.)] +)?/;

/** Set (or clear, if already set) the kind of the selected lines. */
export const block = kind => ed(view => {
  const { state } = view;
  let lines = selectedLines(state);
  if (lines.length > 1) lines = lines.filter(l => l.text.trim());
  const is = { h2: /^## /, h3: /^### /, quote: /^\s*> ?/, ul: /^\s*[-*+] /, ol: /^\s*\d+[.)] / }[kind];
  const off = lines.every(l => is.test(l.text));
  const changes = lines.map((l, i) => {
    const m = PREFIX.exec(l.text);
    const start = l.from + m[1].length, end = l.from + m[0].length;
    const insert = off ? '' : { h2: '## ', h3: '### ', quote: '> ', ul: '- ', ol: `${i + 1}. ` }[kind];
    return { from: start, to: end, insert };
  });
  // A new kind of block needs a blank line above it to be read as one.
  if (!off && lines[0].number > 1) {
    const prev = state.doc.line(lines[0].number - 1).text;
    if (prev.trim() && !is.test(prev)) changes.unshift({ from: lines[0].from, insert: '\n' });
  }
  const set = state.changes(changes);
  view.dispatch({ changes: set, selection: state.selection.map(set, 1), userEvent: 'input', scrollIntoView: true });
});

/** Insert on its own paragraph; `caret` is the offset inside `text`. */
export function insertBlock(view, text, caret = text.length) {
  const { state } = view, l = state.doc.lineAt(state.selection.main.head);
  const at = l.text.trim() ? l.to : l.from;
  const to = l.text.trim() ? l.to : l.to;
  const prev = state.sliceDoc(Math.max(0, at - 2), at), next = state.sliceDoc(to, to + 2);
  const lead = at === 0 || prev === '\n\n' ? '' : prev.endsWith('\n') ? '\n' : '\n\n';
  const tail = to === state.doc.length || next === '\n\n' ? '' : next.startsWith('\n') ? '\n' : '\n\n';
  view.dispatch({
    changes: { from: at, to, insert: lead + text + tail },
    selection: { anchor: at + lead.length + caret },
    userEvent: 'input', scrollIntoView: true,
  });
  view.focus();
}

export const codeBlock = ed(view => insertBlock(view, '```\n\n```', 4));
export const mathBlock = ed(view => insertBlock(view, '$$\n\n$$', 3));
export const rule = ed(view => insertBlock(view, '---\n', 4));

/** Toolbar math button: a formula in a sentence, or a block on an empty line. */
export const math = ed(view => {
  const { state } = view, { main } = state.selection;
  if (main.empty && !state.doc.lineAt(main.head).text.trim()) return mathBlock(view);
  return wrap('$')(view);
});

/** Add a sidenote: a reference here, its text at the end, cursor in the text. */
export const sidenote = ed(view => {
  const { state } = view, text = state.doc.toString();
  const { refs, defs } = footnotes(text), used = new Set([...refs, ...defs].map(r => r.id));
  let n = 1;
  while (used.has(String(n))) n += 1;
  const at = state.selection.main.to;
  const end = text.trimEnd().length;
  const lastLine = text.slice(0, end).split('\n').pop();
  const gap = Math.max(end, at) === 0 ? '\n\n' : /^\[\^[^\]]+\]:/.test(lastLine) && at < end ? '\n' : '\n\n';
  const def = `${gap}[^${n}]: `;
  const tail = Math.max(end, at);
  view.dispatch({
    changes: [{ from: at, insert: `[^${n}]` }, { from: tail, to: text.length, insert: def }],
    selection: { anchor: tail + `[^${n}]`.length + def.length },
    userEvent: 'input', scrollIntoView: true,
  });
});

/** Enter at the end of a sidenote goes back to the sentence that cites it. */
export const leaveNote = view => {
  const { state } = view, { main } = state.selection, l = state.doc.lineAt(main.head);
  const m = /^\[\^([^\]\s]+)\]:/.exec(l.text);
  if (!m || !main.empty || main.head !== l.to) return false;
  const ref = footnotes(state.doc.toString()).refs.find(r => r.id === m[1]);
  if (!ref) return false;
  view.dispatch({ selection: { anchor: ref.to }, scrollIntoView: true });
  return true;
};
