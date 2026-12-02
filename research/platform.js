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


initExplorer(document.querySelector('#prime-options'));
