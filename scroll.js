(() => {
  if (!navigator.maxTouchPoints && !('ontouchstart' in window)) return;
  const root = document.documentElement;
  const atTop = () => window.scrollY <= 0 && !(window.visualViewport?.scale > 1);
  function updateDirection() {
    root.classList.toggle('at-top', atTop());
  }
  updateDirection();
  window.addEventListener('scroll', updateDirection, { passive: true });
  window.addEventListener('pageshow', updateDirection);
  window.visualViewport?.addEventListener('resize', updateDirection, { passive: true });

  // Register before the first gesture for browsers that ignore directional touch-action.
  let start;
  window.addEventListener('touchstart', event => {
    start = event.touches.length === 1 && atTop() ? event.touches[0] : null;
  }, { capture: true, passive: true });
  window.addEventListener('touchmove', event => {
    if (!start || !event.cancelable || event.touches.length !== 1 || !atTop()) return;
    const { clientX, clientY } = event.touches[0];
    if (clientY - start.clientY > Math.abs(clientX - start.clientX)) event.preventDefault();
  }, { capture: true, passive: false });
})();
