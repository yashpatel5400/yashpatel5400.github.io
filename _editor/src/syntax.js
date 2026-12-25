// Text rules shared by the live view and by publishing.

const FENCE = /^ {0,3}(`{3,}|~{3,})/;

/** Ranges of fenced and inline code, where math and notes are not special. */
export function codeRanges(text) {
  const out = [];
  let pos = 0, open = null;
  for (const line of text.split('\n')) {
    const m = FENCE.exec(line);
    if (open) {
      if (m && m[1][0] === open.ch && m[1].length >= open.len && !line.slice(m[0].length).trim()) {
        out.push([open.from, pos + line.length]);
        open = null;
      }
    } else if (m) {
      open = { from: pos, ch: m[1][0], len: m[1].length };
    } else {
      const re = /(`+)(?!`)(.+?)(?<!`)\1(?!`)/g;
      let c;
      while ((c = re.exec(line))) out.push([pos + c.index, pos + c.index + c[0].length]);
    }
    pos += line.length + 1;
  }
  if (open) out.push([open.from, text.length]);
  return out;
}

const hits = (ranges, a, b) => ranges.some(([f, t]) => a < t && b > f);

/**
 * Find TeX. `$$…$$` alone on its lines is display math; `$$…$$` or `$…$` in a
 * sentence is inline. Single dollars follow Pandoc's rule so "$5 and $10" is
 * left alone.
 */
export function mathRanges(text, code = codeRanges(text)) {
  const out = [];
  const double = /(?<!\\)\$\$([\s\S]+?)\$\$/g;
  let m;
  while ((m = double.exec(text))) {
    const from = m.index, to = from + m[0].length;
    if (hits(code, from, to) || /\n\s*\n/.test(m[1])) { double.lastIndex = from + 2; continue; }
    const before = text.slice(text.lastIndexOf('\n', from - 1) + 1, from);
    const nl = text.indexOf('\n', to);
    const after = text.slice(to, nl < 0 ? text.length : nl);
    out.push({ from, to, tex: m[1].trim(), display: !before.trim() && !after.trim(), marks: 2 });
  }
  const taken = out.map(r => [r.from, r.to]);
  const single = /(?<![\\$\w])\$(?![\s$])((?:\\.|[^$\\\n])+?)(?<!\s)\$(?![\d$])/g;
  while ((m = single.exec(text))) {
    const from = m.index, to = from + m[0].length;
    if (hits(code, from, to) || hits(taken, from, to)) continue;
    out.push({ from, to, tex: m[1], display: false, marks: 1 });
  }
  return out.sort((a, b) => a.from - b.from);
}

/** `[^id]` references and `[^id]: …` definitions, numbered in reading order. */
export function footnotes(text, code = codeRanges(text)) {
  const refs = [], defs = [], numbers = new Map();
  const re = /\[\^([^\]\s]+)\](:?)/g;
  let m;
  while ((m = re.exec(text))) {
    if (hits(code, m.index, re.lastIndex)) continue;
    const atLineStart = m.index === 0 || text[m.index - 1] === '\n';
    if (m[2] && atLineStart) {
      let to = m.index + m[0].length;
      if (text[to] === ' ') to += 1;
      defs.push({ id: m[1], from: m.index, to });
    } else {
      if (!numbers.has(m[1])) numbers.set(m[1], numbers.size + 1);
      refs.push({ id: m[1], from: m.index, to: m.index + m[1].length + 3, n: numbers.get(m[1]) });
    }
  }
  return { refs, defs, numbers };
}

/**
 * Jekyll's Markdown only treats `$$` as math, and would read `_` or `{{` inside
 * a formula as its own syntax. Normalise TeX just before a post is published.
 */
export function toPublished(body) {
  const math = mathRanges(body);
  let out = '', last = 0;
  for (const r of math) {
    let lead = body.slice(last, r.from);
    const tex = r.tex.replace(/\{(?=[{%])/g, '{ ');
    if (r.display) {
      lead = lead.replace(/[ \t]+$/, '');
      if ((out + lead) && !/\n\s*\n$/.test(out + lead)) lead = lead.replace(/\n*$/, '\n\n');
      out += lead + '$$\n' + tex + '\n$$';
      last = r.to;
      const rest = body.slice(last);
      if (rest.trim() && !/^[ \t]*\n[ \t]*\n/.test(rest)) {
        out += '\n\n';
        last += /^\s*/.exec(rest)[0].length;
      }
    } else {
      out += lead + '$$' + tex + '$$';
      last = r.to;
    }
  }
  return out + body.slice(last);
}

/** Shared previews use a plain Markdown renderer: spell notes and links out. */
export function toShared(source, siteUrl) {
  let body = '', at = 0;
  for (const m of mathRanges(source)) {        // it reads every `$$` as a display formula
    // Escape punctuation, or the renderer eats "\\," and reads "_" as emphasis.
    const tex = m.tex.replace(/\s*\n\s*/g, ' ').replace(/[\\`*_{}[\]()#+\-.!|<>~,;:&'"=^]/g, '\\$&');
    body += source.slice(at, m.from) + (m.display ? `$$${tex}$$` : `$${tex}$`);
    at = m.to;
  }
  body += source.slice(at);
  const { refs, defs, numbers } = footnotes(body);
  const spans = [
    ...refs.map(r => ({ from: r.from, to: r.to, text: `<sup>${r.n}</sup>` })),
    ...defs.map(d => ({ from: d.from, to: d.to, text: `<sup>${numbers.get(d.id) || '–'}</sup> ` })),
  ].sort((a, b) => a.from - b.from);
  let out = '', last = 0;
  for (const s of spans) { out += body.slice(last, s.from) + s.text; last = s.to; }
  out += body.slice(last);
  out = out.replace(/\{\{\s*["']([^"']+)["']\s*\|\s*(?:relative_url|absolute_url)\s*\}\}/g, (_, p) => siteUrl + p);
  return out.replace(/\]\(\/(?!\/)/g, `](${siteUrl}/`);
}

export function slugify(text) {
  const s = (text || '').normalize('NFKD').replace(/[\u0300-\u036f]/g, '').toLowerCase()
    .replace(/['"’“”]/g, '').replace(/[^a-z0-9]+/g, '-').replace(/^-+|-+$/g, '');
  return s || 'new-post';
}
