/* Behaviour for blog pages: the nav drawer, sidenotes, math and owner links. */
(function () {
  var script = document.currentScript;
  var base = (script && script.getAttribute('data-base')) || '/';
  var nav = document.querySelector('.book-nav');
  var toggle = nav && nav.querySelector('.book-nav-toggle');

  function setOpen(open) {
    nav.classList.toggle('is-open', open);
    toggle.setAttribute('aria-expanded', String(open));
  }
  if (toggle) {
    toggle.addEventListener('click', function () { setOpen(!nav.classList.contains('is-open')); });
    document.addEventListener('keydown', function (e) { if (e.key === 'Escape') setOpen(false); });
    document.addEventListener('click', function (e) { if (!nav.contains(e.target)) setOpen(false); });
  }
  function onScroll() { document.body.classList.toggle('is-scrolled', window.scrollY > 90); }
  window.addEventListener('scroll', onScroll, { passive: true });
  onScroll();

  // Show writing links only in a browser that is signed in to the editor.
  var signedIn = false;
  try {
    signedIn = !!(localStorage.getItem('make-post-draft-api-token-persist-v1') ||
                  sessionStorage.getItem('make-post-draft-api-token-v1'));
  } catch (err) { /* storage blocked */ }
  if (signedIn) {
    document.querySelectorAll('[data-owner]').forEach(function (el) { el.hidden = false; });
    document.querySelectorAll('[data-visitor]').forEach(function (el) { el.hidden = true; });
  }

  function typesetMath(root) {
    if (!/\\\(|\\\[|\$\$/.test(root.textContent)) return Promise.resolve();
    var css = document.createElement('link');
    css.rel = 'stylesheet';
    css.href = base + 'static/katex/katex.min.css';
    document.head.appendChild(css);
    function load(src) {
      return new Promise(function (ok, fail) {
        var s = document.createElement('script');
        s.src = base + src; s.onload = ok; s.onerror = fail;
        document.head.appendChild(s);
      });
    }
    return load('static/katex/katex.min.js')
      .then(function () { return load('static/katex/auto-render.min.js'); })
      .then(function () {
        window.renderMathInElement(root, {
          delimiters: [
            { left: '\\[', right: '\\]', display: true },
            { left: '\\(', right: '\\)', display: false },
            { left: '$$', right: '$$', display: true }
          ],
          throwOnError: false
        });
      }).catch(function () { /* leave the TeX source readable */ });
  }

  var post = document.querySelector('[data-post]');
  if (!post) {
    var index = document.querySelector('main');
    if (index && document.querySelector('.blog-list')) typesetMath(index);
    return;
  }

  // List the post's own headings under its entry in the nav.
  var list = document.querySelector('[data-headings]');
  var heads = post.querySelectorAll('h1, h2');
  if (list && heads.length) {
    heads.forEach(function (h, i) {
      if (!h.id) h.id = 'section-' + (i + 1);
      var a = document.createElement('a');
      a.href = '#' + h.id;
      a.textContent = h.textContent;
      var li = document.createElement('li');
      li.appendChild(a);
      list.appendChild(li);
    });
    list.hidden = false;
  }

  // Lift footnotes into the margin, level with the paragraph that cites them.
  var notes = [];
  function buildSidenotes() {
    var refs = post.querySelectorAll('a.footnote, sup > a[href^="#fn"]');
    var made = 0;
    refs.forEach(function (ref) {
      var item = document.getElementById(decodeURIComponent(ref.getAttribute('href').slice(1)));
      if (!item || item.dataset.placed) return;
      item.dataset.placed = '1';
      var block = ref;
      while (block.parentElement !== post) block = block.parentElement;
      var note = document.createElement('aside');
      note.className = 'sidenote';
      note.innerHTML = item.innerHTML;
      note.querySelectorAll('.reversefootnote').forEach(function (b) { b.remove(); });
      var n = document.createElement('span');
      n.className = 'n';
      n.textContent = ref.textContent;
      (note.querySelector('p') || note).prepend(n);
      post.insertBefore(note, block);
      notes.push({ note: note, block: block });
      made += 1;
    });
    if (made) document.body.classList.add('has-sidenotes');
  }
  function placeSidenotes() {
    var floor = 0;
    var narrow = window.matchMedia('(max-width: 960px)').matches;
    notes.forEach(function (n) {
      post.insertBefore(n.note, narrow ? n.block.nextSibling : n.block);
    });
    var top = post.getBoundingClientRect().top;
    post.querySelectorAll('.sidenote').forEach(function (note) {
      note.style.transform = '';
      if (getComputedStyle(note).position !== 'absolute') return;
      var y = note.getBoundingClientRect().top - top;
      var push = Math.max(0, floor - y);
      if (push) note.style.transform = 'translateY(' + push + 'px)';
      floor = y + push + note.offsetHeight + 20;
    });
  }
  typesetMath(post).then(function () {
    buildSidenotes();
    placeSidenotes();
    if (document.fonts && document.fonts.ready) document.fonts.ready.then(placeSidenotes);
    window.addEventListener('resize', placeSidenotes);
    window.addEventListener('load', placeSidenotes);
  });
})();
