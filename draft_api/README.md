# Draft API

SQLite-backed authenticated API for editor drafts.

`/edit/` can use this API in two modes:

1. `token` mode: static bearer token (`DRAFT_DB_TOKEN`).
2. `session` mode (recommended): passphrase login at `POST /api/session`, which returns a short-lived bearer token.

No auth secret is stored in this repo.

## Local Run (session mode, recommended)

```bash
cd /Users/yash/Documents/Personal/yashpatel5400.github.io
export DRAFT_DB_OWNER_PASSPHRASE='your-strong-passphrase'
export DRAFT_DB_SESSION_SECRET='long-random-secret-at-least-32-bytes'
python3 draft_api/server.py
```

## Local Run (legacy static token mode)

```bash
cd /Users/yash/Documents/Personal/yashpatel5400.github.io
export DRAFT_DB_TOKEN='replace-with-a-long-random-token'
python3 draft_api/server.py
```

## Editor Config

In `/Users/yash/Documents/Personal/yashpatel5400.github.io/_data/editor.yml`:

```yaml
draft_api_base: "http://127.0.0.1:8787"
draft_api_auth_mode: "session" # or "token"
draft_id: "main"
```

## Environment Variables

- `DRAFT_DB_HOST` (default: `127.0.0.1`)
- `DRAFT_DB_PORT` (default: `8787`, falls back to `PORT` if set)
- `DRAFT_DB_PATH` (default: `draft_api/drafts.sqlite3`)
- `DRAFT_DB_ALLOWED_ORIGINS` (comma-separated CORS allowlist)
- `DRAFT_DB_SESSION_TTL_SECONDS` (default: `28800`, 8 hours)
- `DRAFT_DB_LOGIN_WINDOW_SECONDS` (default: `300`)
- `DRAFT_DB_LOGIN_MAX_ATTEMPTS` (default: `10`)

Auth variables:

- Session mode: `DRAFT_DB_OWNER_PASSPHRASE` + `DRAFT_DB_SESSION_SECRET`
- Token mode: `DRAFT_DB_TOKEN`

GitHub publish variables:

- `DRAFT_DB_GITHUB_TOKEN` (PAT with `contents:write` access on the site repo)
- `DRAFT_DB_GITHUB_REPO` (example: `yashpatel5400/yashpatel5400.github.io`)
- `DRAFT_DB_GITHUB_BRANCH` (default: `master`)
- `DRAFT_DB_GITHUB_TIMEOUT_SECONDS` (default: `20`)

Shared preview variables:

- `DRAFT_DB_PREVIEW_BASE_URL` (optional absolute base URL used in generated share links; defaults to request host)
- `DRAFT_DB_PREVIEW_SITE_BASE` (default: `https://ypatel.io`; used for CSS assets in preview pages)
- `DRAFT_DB_PREVIEW_TTL_SECONDS` (default: `1209600`, 14 days)

## Deploying Remotely

Any host that can run Python works (Fly.io, Railway, Render, VPS, etc.).

Requirements:

1. Persist the SQLite file by mounting a volume.
2. Set `DRAFT_DB_ALLOWED_ORIGINS` to your site origin(s), for example:
   - `https://ypatel.io,https://yashpatel5400.github.io`
3. Set secrets as host environment variables (never in git).
4. Set GitHub publish secrets (`DRAFT_DB_GITHUB_TOKEN` and `DRAFT_DB_GITHUB_REPO`) on the host.
5. Update `draft_api_base` in `/Users/yash/Documents/Personal/yashpatel5400.github.io/_data/editor.yml` to your deployed API URL.

## API

- `GET /health` (no auth)
- `POST /api/session` (session mode only)
- `GET /api/drafts` (Bearer token)
- `GET /api/drafts/<draft_id>` (Bearer token)
- `PUT /api/drafts/<draft_id>` (Bearer token)
- `DELETE /api/drafts/<draft_id>` (Bearer token)
- `GET /api/drafts/<draft_id>/autosaves` (Bearer token)
- `GET /api/drafts/<draft_id>/autosaves/<autosave_id>` (Bearer token)
- `POST /api/drafts/<draft_id>/autosaves` (Bearer token)
- `GET /api/posts` (Bearer token)
- `GET /api/posts/<filename>.md` (Bearer token)
- `POST /api/publish` (Bearer token)
- `POST /api/images` (Bearer token; `filename`, `content_base64`; commits to `static/images/blog/`)
- `POST /api/previews` (Bearer token, create shareable preview link)
- `GET /preview/<preview_id>` (public, read-only shared preview page)
- `GET /api/previews/<preview_id>/comments` (public, list saved preview comments)
- `POST /api/previews/<preview_id>/comments` (public, add comment anchored to highlighted text)
- `DELETE /api/previews/<preview_id>/comments/<comment_id>` (public, delete one comment with per-comment delete token)

`PUT` payload fields:

- `title`
- `date`
- `body`
- `filename`
- `markdown`
- `source_post_filename` (optional)

`POST /api/publish` payload fields:

- `title` (required)
- `date` (required, `YYYY-MM-DD`)
- `body` (required)
- `filename` (optional; omit for auto `YYYY-MM-DD-slug.md`)
- `source_draft_id` (optional; links publish back to draft record)

`POST /api/drafts/<draft_id>/autosaves` payload fields:

- `title`
- `date`
- `body`
- `filename`
- `markdown`
- `source_post_filename` (optional)

`POST /api/previews/<preview_id>/comments` payload fields:

- `is_global` (optional boolean; set `true` for a bottom-of-page global comment)
- `start_offset` (required for inline comments; character offset in rendered preview text)
- `end_offset` (required for inline comments; end character offset)
- `quote` (required for inline comments; short text of the highlighted selection)
- `comment` (required)
- `commenter` (optional display name; defaults to `Anonymous`)

`POST /api/previews/<preview_id>/comments` response fields:

- `comment` (saved comment object)
- `delete_token` (secret token for deleting this comment later from the same client)

`DELETE /api/previews/<preview_id>/comments/<comment_id>`:

- Header `X-Comment-Delete-Token` required (or `?token=` query fallback)
