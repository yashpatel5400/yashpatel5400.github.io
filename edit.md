---
layout: editor
title: Write
permalink: /edit/
sitemap: false
---
<div id="editor" hidden
  data-api="{{ site.data.editor.draft_api_base }}"
  data-base="{{ '/' | relative_url }}"
  data-site="https://ypatel.io"
  data-repo="{{ site.blog_editor_repo }}"
  data-branch="{{ site.blog_editor_branch }}">

<div class="nav-anchor">
<nav class="book-nav" aria-label="Posts">
  <a class="book-nav-title" href="{{ '/blog/' | relative_url }}"><span>Yash</span> <span>Patel</span></a>
  <button type="button" class="book-nav-toggle" aria-expanded="false" aria-controls="library"><span aria-hidden="true">≡</span><span class="sr-only">Your posts</span></button>
  <div class="book-nav-body" id="library">
    <button type="button" class="button" data-new>New post</button>
    <h2>Drafts</h2>
    <ul data-drafts></ul>
    <p data-no-drafts>No drafts yet.</p>
    <h2>Published</h2>
    <ul data-posts></ul>
    <p data-no-posts>Nothing published yet.</p>
    <div class="turn"><a href="{{ '/blog/' | relative_url }}">↑ Blog</a><button type="button" data-signout>Sign out</button></div>
  </div>
</nav>
</div>

<main class="page">
  <div class="tools" role="toolbar" aria-label="Formatting">
    <button type="button" data-act="bold" aria-label="Bold" title="Bold (⌘B)"><b>B</b></button>
    <button type="button" data-act="italic" aria-label="Italic" title="Italic (⌘I)"><i>I</i></button>
    <button type="button" data-act="h2" title="Heading (⌘⌥1)">Heading</button>
    <button type="button" data-act="h3" title="Subheading (⌘⌥2)">Subheading</button>
    <button type="button" data-act="quote" title="Quote (⌘⇧9)">Quote</button>
    <button type="button" data-act="ul" title="Bulleted list (⌘⇧8)" aria-label="Bulleted list">• List</button>
    <button type="button" data-act="ol" title="Numbered list (⌘⇧7)" aria-label="Numbered list">1. List</button>
    <button type="button" data-act="link" title="Link (⌘K)">Link</button>
    <button type="button" data-act="math" title="Math, in TeX">Math</button>
    <button type="button" data-act="code" title="Code (⌘E)">Code</button>
    <button type="button" data-act="image" title="Image: you can also paste or drop one">Image</button>
    <button type="button" data-act="note" title="Sidenote: shown in the margin">Note</button>
  </div>

  <div class="sheet">
    <label class="sr-only" for="post-title">Title</label>
    <textarea id="post-title" class="page-title" rows="1" placeholder="Title"></textarea>
    <p class="page-date"><label class="sr-only" for="post-date">Date</label><input type="date" id="post-date"></p>
    <div class="surface" data-body></div>
  </div>

  <aside class="desk" aria-label="This post">
    <p class="desk-kind" data-kind>Draft</p>
    <p class="desk-status" data-status role="status"></p>
    <button type="button" class="button" data-publish>Publish</button>
    <ul>
      <li><button type="button" data-preview aria-pressed="false" title="⌘↵">Preview</button></li>
      <li><button type="button" data-share>Share draft</button></li>
      <li><button type="button" data-history>History</button></li>
    </ul>
    <p class="desk-words" data-words></p>
    <p class="desk-note" data-note role="alert" hidden></p>
  </aside>
</main>

<script type="application/json" data-titles>{ {% for post in site.posts %}{{ post.path | split: '/' | last | jsonify }}: {{ post.title | jsonify }}{% unless forloop.last %}, {% endunless %}{% endfor %} }</script>

<input type="file" id="image-file" accept="image/png,image/jpeg,image/webp,image/gif" multiple hidden>

<dialog id="dialog-signin" aria-labelledby="signin-h"><form method="dialog">
  <h2 id="signin-h">Sign in to write</h2>
  <input type="text" name="username" value="yash" autocomplete="username" hidden>
  <label>Passphrase <input type="password" autocomplete="current-password" required></label>
  <p class="warn" data-error role="alert"></p>
  <div class="row"><a href="{{ '/blog/' | relative_url }}">Back to the blog</a><button type="submit" class="button">Sign in</button></div>
</form></dialog>

<dialog id="dialog-publish" aria-labelledby="publish-h"><form method="dialog">
  <h2 id="publish-h">Publish this post?</h2>
  <label>Date <input type="date" name="date" required></label>
  <label>Address <input type="text" name="slug" required spellcheck="false"></label>
  <p class="url" data-url></p>
  <p class="warn" data-warn role="alert"></p>
  <div class="row"><button type="button" data-close>Cancel</button><button type="submit" class="button" data-confirm>Publish</button></div>
</form></dialog>

<dialog id="dialog-link" aria-labelledby="link-h"><form method="dialog">
  <h2 id="link-h">Add a link</h2>
  <label>Text <input type="text" name="text"></label>
  <label>Address <input type="text" name="url" inputmode="url" placeholder="https://" spellcheck="false"></label>
  <div class="row"><button type="button" data-close>Cancel</button><button type="submit" class="button" value="ok">Add link</button></div>
</form></dialog>

<dialog id="dialog-share" aria-labelledby="share-h">
  <h2 id="share-h">Share this draft</h2>
  <p>Anyone with this link can read this version and leave comments. It doesn’t change as you keep writing.</p>
  <input type="text" readonly aria-label="Share link">
  <p data-copied role="status"></p>
  <div class="row"><button type="button" data-close>Done</button><button type="button" class="button" data-copy>Copy link</button></div>
</dialog>

<dialog id="dialog-history" aria-labelledby="history-h">
  <h2 id="history-h">History</h2>
  <p>Choose a version to bring it back.</p>
  <ul class="versions"></ul>
  <p data-empty>No earlier versions yet. One is kept every few minutes while you write, and each time you press ⌘S.</p>
  <div class="row"><button type="button" data-close>Close</button></div>
</dialog>

<dialog id="dialog-ask" aria-labelledby="ask-h"><form method="dialog">
  <h2 id="ask-h"></h2><p></p>
  <div class="row"><button type="submit" value="">Cancel</button><button type="submit" class="button" value="ok"></button></div>
</form></dialog>
</div>
<noscript>The editor needs JavaScript.</noscript>
