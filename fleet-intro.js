// Legacy cached pages: release the retired typewriter gate without drawing an overlay.
(() => {
  const root=document.documentElement;
  if(root.dataset.fleetPreflight==='1')root.dataset.fleetPreflight='done';
  if(document.body)delete document.body.dataset.fleetOpening;
})();
