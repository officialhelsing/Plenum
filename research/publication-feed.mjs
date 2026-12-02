export function researchCatalogue(records, supplement, artifact) {
  const papers = [...records, supplement].map(r => ({
    id: r.id, title: r.title, area: 'Research', kind: r === supplement ? 'Supplement' : 'Paper',
    url: 'paper-' + r.id + '.html', summary: r.homeSummary || r.result,
    artifacts: [
      artifact(r.pdf, 'publication'),
      ...r.files.map(name => artifact('proofs/' + r.id + '/' + name, 'supplementary-file')),
      ...(r.archivePdf ? [artifact(r.archivePdf, 'archived-edition')] : []),
      ...(r.figure ? [artifact(r.figure.image, 'figure')] : [])
    ]
  }));
  return { schemaVersion: 1, entries: papers };
}
