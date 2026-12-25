---
layout: landing
title: AI for Science Reading Group
permalink: /ai-for-science-reading-group/
slack_invite: http://ai-for-science-sf.slack.com/
signup_form: https://docs.google.com/spreadsheets/d/1l1CQtxwq7mSs1Zdt0TiZWXl-MyegZVNZa028RaSKADA/edit?usp=sharing
notes_doc: https://example.com/ai4s-notes
drive_link: https://example.com/ai4s-archive
meeting_day_time: "Sundays · TBD"
meeting_location: "San Francisco (in-person)"
next_session:
  date: "TBD"
  time: "TBD"
  title: "TBD"
  presenter: "TBD"
  paper_title: ""
  paper_link: ""
  location: "San Francisco (in-person)"
  abstract: ""
  deck_link: ""
  notes_link: ""
past_sessions: []
resources:
  - label: "Slack workspace"
    href: http://ai-for-science-sf.slack.com/
    description: "Day-to-day coordination, quick paper polls, and reminders."
  - label: "Slides & notes archive"
    href: https://example.com/ai4s-archive
    description: "Decks and shared notes from sessions."
  - label: "Running notes"
    href: https://example.com/ai4s-notes
    description: "Living document of discussion summaries and open questions."
---

<header class="cover cover-text">
<h1 class="cover-title">{{ page.title }}</h1>
<p class="cover-lead">Application-focused reading group where we dissect state-of-the-art methods seeking to accelerate the process of scientific discovery.</p>
<p class="cover-facts"><span>{{ page.meeting_day_time }}</span> <span>{{ page.meeting_location }}</span></p>
<p class="cover-actions"><a class="cover-button" href="{{ page.slack_invite }}">Join the Slack</a> <a href="{{ page.signup_form }}">Propose a paper</a></p>
</header>
<nav class="home-bar" aria-label="Sections">
<a class="home-bar-name" href="{{ '/' | relative_url }}">Yash Patel</a>
<div class="home-bar-links">
<a href="#next-session">Next session</a>
<a href="#past-sessions">Past sessions</a>
<a href="#resources">Resources</a>
</div>
</nav>

<main class="home-body">

<section class="part" id="next-session">
<h2 class="part-title">Next session</h2>
{% assign next = page.next_session %}
<div class="entry-block">
{% if next.title and next.title != '' and next.title != 'TBD' %}
<h3 class="session-title">{{ next.title }}</h3>
<p class="entry-venue">{{ next.presenter }}{% if next.paper_title != '' %}, {% if next.paper_link != '' %}<a href="{{ next.paper_link }}">{{ next.paper_title }}</a>{% else %}{{ next.paper_title }}{% endif %}{% endif %}</p>
{% if next.abstract != '' %}<p class="session-text">{{ next.abstract }}</p>{% endif %}
{% else %}
<h3 class="session-title">Next session details coming soon</h3>
<p class="session-text">We’re finalizing the paper and presenter. Check back soon or <a href="{{ page.signup_form }}">propose a paper</a>.</p>
{% endif %}
<div class="entry-margin session-facts">
<dl>
<dt>When</dt><dd>{% if next.date != 'TBD' %}{{ next.date }}, {{ next.time }}{% else %}Weekly, date TBD{% endif %}</dd>
<dt>Where</dt><dd>{{ next.location }}</dd>
<dt>Flow</dt><dd>30 min walkthrough, 30 min discussion, wrap-up</dd>
</dl>
{% if next.paper_link != '' %}<a href="{{ next.paper_link }}">Paper</a>{% endif %}
{% if next.deck_link != '' %}<a href="{{ next.deck_link }}">Deck</a>{% endif %}
{% if next.notes_link != '' %}<a href="{{ next.notes_link }}">Notes</a>{% endif %}
</div>
</div>
</section>

<section class="part" id="past-sessions">
<h2 class="part-title">Recent sessions</h2>
{% if page.past_sessions and page.past_sessions.size > 0 %}
{% for session in page.past_sessions %}
<div class="entry-block">
<p class="entry-title">{% if session.paper_link %}<a href="{{ session.paper_link }}">{{ session.title }}</a>{% else %}{{ session.title }}{% endif %}</p>
<p class="entry-venue">{{ session.presenter }}</p>
{% if session.takeaway %}<p class="entry-authors">{{ session.takeaway }}</p>{% endif %}
<div class="entry-margin"><span>{{ session.date }}</span>
{% if session.deck_link %}<a href="{{ session.deck_link }}">Slides</a>{% endif %}
{% if session.recording_link %}<a href="{{ session.recording_link }}">Recording</a>{% endif %}
</div>
</div>
{% endfor %}
{% else %}
<p>We’ll post materials after our first session. In the meantime, grab details above or propose a paper.</p>
{% endif %}
<p class="session-more"><a href="{{ page.drive_link }}">Browse the archive</a></p>
</section>

<section class="part" id="resources">
<h2 class="part-title">Resources</h2>
{% for resource in page.resources %}
<div class="entry-block is-short">
<p class="entry-title"><a href="{{ resource.href }}">{{ resource.label }}</a></p>
<p class="entry-authors">{{ resource.description }}</p>
</div>
{% endfor %}
</section>

<section class="part" id="sponsorship">
<h2 class="part-title">Sponsorship</h2>
<p>If you’d like to support snacks, space, or speakers, reach out to <a href="mailto:ypatel5400@gmail.com">ypatel5400@gmail.com</a>.</p>
</section>

<section class="part" id="organizers">
<h2 class="part-title">Organizers</h2>
<div class="entry-block is-short">
<p class="entry-title"><a href="https://ypatel.io">Yash Patel</a></p>
<p class="entry-authors">Research Engineer @ <a href="https://harmonic.fun">Harmonic</a>.</p>
</div>
<div class="entry-block is-short">
<p class="entry-title"><a href="https://www.linkedin.com/in/alexbeatson/">Alex Beatson</a></p>
<p class="entry-authors">Co-Founder of <a href="https://www.axi.om/">Axiom Bio</a>.</p>
</div>
</section>

</main>
