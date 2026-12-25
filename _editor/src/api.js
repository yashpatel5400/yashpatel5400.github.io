// Client for the draft API (draft_api/server.py).

const SESSION = 'make-post-draft-api-token-v1';
const PERSIST = 'make-post-draft-api-token-persist-v1';

export class AuthError extends Error {}
export class OfflineError extends Error {}

export function createApi(base) {
  let token = '';
  try { token = sessionStorage.getItem(SESSION) || localStorage.getItem(PERSIST) || ''; } catch { /* blocked */ }

  function setToken(value) {
    token = value;
    try {
      if (value) { sessionStorage.setItem(SESSION, value); localStorage.setItem(PERSIST, value); }
      else { sessionStorage.removeItem(SESSION); localStorage.removeItem(PERSIST); }
    } catch { /* blocked */ }
  }

  async function send(method, path, body, auth = true) {
    if (auth && !token) throw new AuthError('Signed out.');
    const used = token;
    const init = { method, headers: {} };
    if (auth) init.headers.Authorization = 'Bearer ' + token;
    if (body !== undefined) { init.headers['Content-Type'] = 'application/json'; init.body = JSON.stringify(body); }
    let res;
    // The server sleeps when idle, so give the first request time to wake it.
    // Only requests that are safe to repeat are repeated.
    const tries = method === 'GET' || method === 'PUT' || path === '/api/session' ? 3 : 1;
    for (let i = 0; ; i += 1) {
      try {
        res = await fetch(base + path, init);
        if (![502, 503, 504].includes(res.status) || i + 1 >= tries) break;
      } catch (err) {
        if (i + 1 >= tries) throw new OfflineError('Can’t reach the server.');
      }
      await new Promise(r => setTimeout(r, 600 * (i + 1)));
    }
    const data = await res.json().catch(() => ({}));
    if (res.status === 401 && auth) { if (used === token) setToken(''); throw new AuthError('Signed out.'); }
    if (!res.ok) { const e = new Error(data.error || `Request failed (${res.status}).`); e.status = res.status; throw e; }
    return data;
  }

  const id = encodeURIComponent;
  return {
    get signedIn() { return !!token; },
    signOut: () => setToken(''),
    async signIn(passphrase) { setToken((await send('POST', '/api/session', { passphrase }, false)).token); },
    drafts: async () => (await send('GET', '/api/drafts')).drafts || [],
    draft: async i => (await send('GET', '/api/drafts/' + id(i))).draft,
    saveDraft: async (i, d) => (await send('PUT', '/api/drafts/' + id(i), d)).draft,
    deleteDraft: i => send('DELETE', '/api/drafts/' + id(i)),
    versions: async i => (await send('GET', `/api/drafts/${id(i)}/autosaves?limit=100`)).autosaves || [],
    version: async (i, v) => (await send('GET', `/api/drafts/${id(i)}/autosaves/${id(v)}`)).autosave,
    saveVersion: async (i, d) => (await send('POST', `/api/drafts/${id(i)}/autosaves`, d)).autosave,
    posts: async () => (await send('GET', '/api/posts')).posts || [],
    post: async f => (await send('GET', '/api/posts/' + id(f))).post,
    deletePost: f => send('DELETE', '/api/posts/' + id(f)),
    publish: async p => (await send('POST', '/api/publish', p)).post,
    share: async p => (await send('POST', '/api/previews', p)).preview_url,
    uploadImage: async p => (await send('POST', '/api/images', p)).path,
  };
}
