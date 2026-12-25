---
layout: default
title: Blog
permalink: /blog/
---
<h1 class="page-title is-part">Blog</h1>
<p class="blog-tools"><a href="{{ '/edit/' | relative_url }}?new=1" data-owner hidden>Write a new post</a></p>
{% assign total = site.posts | size %}
{% assign posts_by_year = site.posts | group_by_exp: "post", "post.date | date: '%Y'" %}
{% for year in posts_by_year %}
<h2 class="contents-part">{{ year.name }}</h2>
<ul class="contents-list blog-list">
{% for post in year.items %}
{% assign n = 0 %}{% for p in site.posts %}{% if p.url == post.url %}{% assign n = total | minus: forloop.index0 %}{% endif %}{% endfor %}
<li><span class="num">{{ n }}.</span><span><a class="entry" href="{{ post.url | relative_url }}">{{ post.title }}</a><span class="sub when">{{ post.date | date: "%B %-d" }}<a class="owner-link" data-owner hidden href="{{ '/edit/' | relative_url }}?post={{ post.path | split: '/' | last }}">Edit</a></span><span class="sub">{{ post.excerpt | split: '<div class="footnotes"' | first | strip_html | strip | truncatewords: 32, "…" }}</span></span></li>
{% endfor %}
</ul>
{% endfor %}
{% if total == 0 %}<p>No posts yet.</p>{% endif %}
<p class="blog-tools" data-visitor><a href="{{ '/edit/' | relative_url }}">Sign in to write</a></p>
