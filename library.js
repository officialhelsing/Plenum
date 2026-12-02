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
initLibrary(document.querySelector('#library-controls'));
