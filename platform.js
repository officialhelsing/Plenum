function initLibrary(form) {
  const search = form.querySelector('#library-query');
  const area = form.querySelector('#library-area');
  const kind = form.querySelector('#library-kind');
  const count = document.querySelector('#library-count');
  const empty = document.querySelector('#library-empty');
  const rows = [...document.querySelectorAll('#library-entries li')];
  const normalize = value => value.normalize('NFKD').replace(/[\u0300-\u036f]/g, '').toLowerCase();
  const text = rows.map(row => normalize(row.textContent));
  function filter(updateURL) {
    const terms = normalize(search.value.trim()).split(/\s+/).filter(Boolean);
    let visible = 0;
    rows.forEach((row, index) => {
      row.hidden = (area.value && row.dataset.area !== area.value) ||
        (kind.value && row.dataset.kind !== kind.value) || !terms.every(term => text[index].includes(term));
      if (!row.hidden) visible++;
    });
    count.textContent = visible + ' of ' + rows.length + ' entries';
    empty.hidden = visible !== 0;
    if (updateURL) {
      const url = new URL(location.href);
      for (const [key, value] of [['q', search.value.trim()], ['area', area.value], ['kind', kind.value]]) {
        if (value) url.searchParams.set(key, value);
        else url.searchParams.delete(key);
      }
      history.replaceState(null, '', url);
    }
  }
  function restore() {
    const params = new URLSearchParams(location.search);
    search.value = params.get('q') || '';
    for (const [select, key] of [[area, 'area'], [kind, 'kind']]) {
      const desired = params.get(key);
      select.value = [...select.options].some(option => option.value === desired) ? desired : '';
    }
    filter(false);
  }
  form.addEventListener('submit', event => { event.preventDefault(); filter(true); });
  form.addEventListener('input', () => filter(true));
  document.querySelector('#library-reset').addEventListener('click', () => {
    form.reset(); filter(true); search.focus();
  });
  window.addEventListener('popstate', restore);
  restore();
  form.hidden = false;
}

function initExplorer(options) {
  const checkboxes = [...options.querySelectorAll('input')];
  const rows = [...document.querySelectorAll('.prime-sets li')];
  const clear = document.querySelector('#clear-primes');
  function filter() {
    const selected = checkboxes.filter(input => input.checked).map(input => input.value);
    let n = 0;
    for (const row of rows) {
      const primes = row.dataset.primes.split(' ');
      row.hidden = !selected.every(prime => primes.includes(prime));
      if (!row.hidden) n++;
    }
    document.querySelector('#prime-count').textContent = n + ' of ' + rows.length + ' sets';
    clear.hidden = !selected.length;
  }
  options.addEventListener('change', filter);
  clear.addEventListener('click', () => {
    for (const input of checkboxes) input.checked = false;
    filter(); checkboxes[0].focus();
  });
  options.hidden = false;
  filter();
}

function initIntegrity(panel) {
  const form = panel.querySelector('form');
  const input = form.querySelector('#file-input');
  const reference = form.querySelector('#digest-input');
  const submit = form.querySelector('[type=submit]');
  const sample = form.querySelector('#sample-check');
  const status = panel.querySelector('#check-status');
  const output = panel.querySelector('#check-result');
  const hash = output.querySelector('#checked-hash');
  const limit = 64 * 1024 * 1024;
  let run = 0;
  let result = null;
  function resetOutput() {
    run++;
    result = null;
    status.textContent = '';
    hash.textContent = '';
    output.hidden = true;
    submit.disabled = !input.files.length;
  }
  if (!window.crypto?.subtle) {
    status.textContent = 'Open this tool over HTTPS in a browser with Web Crypto support.';
    return;
  }
  sample.disabled = false;
  form.addEventListener('input', resetOutput);
  async function check(example) {
    resetOutput();
    const current = run;
    const file = input.files[0];
    const expected = example ? panel.dataset.digest : reference.value.trim().toLowerCase();
    if (!example && !file) { status.textContent = 'Choose a file to check.'; return; }
    if (expected && !/^[0-9a-f]{64}$/.test(expected)) {
      status.textContent = 'Enter exactly 64 hexadecimal characters for the expected SHA-256.'; reference.focus(); return;
    }
    if (!example && file.size > limit) { status.textContent = 'Choose a file of 64 MiB or smaller.'; return; }
    status.textContent = example ? 'Reading the published example…' : 'Calculating SHA-256…';
    submit.disabled = true;
    try {
      let bytes;
      if (example) {
        const response = await fetch(panel.dataset.example);
        if (!response.ok) throw new Error('Example unavailable');
        bytes = await response.arrayBuffer();
      } else { bytes = await file.arrayBuffer(); }
      if (current !== run) return;
      const buffer = await crypto.subtle.digest('SHA-256', bytes);
      if (current !== run) return;
      const digest = Array.from(new Uint8Array(buffer), byte => byte.toString(16).padStart(2, '0')).join('');
      const name = example ? panel.dataset.example.split('/').pop() : file.name;
      const match = expected ? digest === expected : null;
      result = { algorithm: 'SHA-256', file: name, bytes: bytes.byteLength, digest, expected: expected || null, match };
      const verdict = match === null ? 'Fingerprint calculated' : match ? 'Fingerprint matches' : 'Fingerprint differs';
      status.textContent = verdict + ' · ' + name;
      hash.textContent = digest;
      output.hidden = false;
    } catch {
      if (current === run) status.textContent = example ? 'The sample could not be read. Try again or choose a local file.' : 'The file could not be read. Select it again to retry.';
    } finally {
      if (current === run) submit.disabled = !input.files.length;
    }
  }
  form.addEventListener('submit', event => { event.preventDefault(); check(false); });
  sample.addEventListener('click', () => { form.reset(); check(true); });
  output.querySelector('#save-check').addEventListener('click', () => {
    if (!result) return;
    const blob = new Blob([JSON.stringify(result, null, 2) + '\n'], {type: 'application/json'});
    const url = URL.createObjectURL(blob);
    const link = document.createElement('a');
    link.href = url;
    link.download = 'plenum-sha256.json';
    link.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  });
}
const library = document.querySelector('#library-controls');
const explorer = document.querySelector('#prime-options');
const integrity = document.querySelector('#integrity-tool');
if (library) initLibrary(library);
if (explorer) initExplorer(explorer);
if (integrity) initIntegrity(integrity);
