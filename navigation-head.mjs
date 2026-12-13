import { readFileSync } from 'node:fs';

// Register before the first frame, even if styles or the artwork are still loading.
const code = readFileSync(new URL('./navigation.js', import.meta.url), 'utf8').trim();
export function navigationHead(base) {
  return `<style media="(prefers-reduced-motion: no-preference) and (forced-colors: none)">@view-transition { navigation: auto; }</style>
  <link rel="preload" as="image" href="${base}starlight.png" fetchpriority="low" media="(prefers-reduced-motion: no-preference) and (forced-colors: none)">
  <script data-base="${base}">${code}</script>`;
}
