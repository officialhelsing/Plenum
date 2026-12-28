# Add a paper

The Research build also publishes `entries.json`, the public research feed. Each paper or supplement contributes its article link and the byte lengths and SHA-256 digests of its hosted files. Run `node build.mjs` from the parent Plenum directory to refresh the journal and publication feed together.

The publication source is `catalogue.json`. The generated Research landing page, archive, and individual paper pages all read from the same records at build time.

Identify a published paper by title and publication date. Keep internal edition labels out of the manuscript, PDF metadata, catalogue entry and public download names.

1. Put the approved PDF in `papers/`. Keep its filename stable once people start linking to it. Put any approved supplementary files in `proofs/<id>/`, using the exact published file bytes.
2. Append one record to `catalogue.json`. Give it a permanent ID and the publication time with its time-zone offset. State the actual finding in `result` and explain what the proof or replay checks in `evidence`. Supply the public filenames in `files`. A publication without separate attachments can use an empty list.
3. For a Lean-backed result, list the main theorem’s `.lean` file first, followed by its supporting modules and the replay ZIP. Publish the same source bytes that are in the verified bundle. Use the verified public model designation for the credit line. Omit that field if the model is unknown. Check the public copy of the PDF, its metadata and attachments, and the unpacked bundle before release.
4. From this directory, run `node build.mjs`. The build checks the file references, generates the static pages, and sorts by publication time. To preview locally, run `node preview.mjs` and open `http://127.0.0.1:4817/`. Restart the preview process after adding a record to refresh its file list.

This example uses a paper already in the catalogue. Use its shape with the next paper’s own values.

```json
{
  "id": "pentagon-gluings",
  "title": "Pentagon gluings and cubic edge colorings modulo three",
  "published": "2026-11-28T13:01:35.341Z",
  "pdf": "papers/pentagon-gluings-modulo-three-9e83a1c978.pdf",
  "pages": 7,
  "model": "GPT-6.2 Astra Extra High",
  "result": "In a nonempty ring of the labelled pentagon blocks defined in the paper, the number of coloring orbits is 2 modulo 3 when the cyclic orders agree in parity in every block. A mismatch in any block gives 0 modulo 3.",
  "evidence": "Lean checks the single-block Smith certificates and proves the parity criterion for rings of arbitrary positive length.",
  "files": ["PentagonSmith.lean", "proof.zip"]
}
```

The archive sorts papers by publication date. The feed can use `homeSummary` for a shorter abstract. The landing page pairs three editorial selections in `highlights.mjs` with their illustrations. Use catalogue IDs for standalone papers and the published PDF path and date for a series volume. Check that the illustration and summary match the paper before featuring it.

Each entry in `findings.json` connects a paper with an example, its status and a diagram in `highlights.mjs` and `highlights.js`. Keep the quantities, labels and claims in sync. A return visit opens the next example when browser storage is available. The reader controls changes during a visit.

For changes limited to these two sections, run `node research/build.mjs --highlights` from the parent Plenum directory. This preserves the deployed masthead, hero and surrounding page. Check `git diff -- research/index.html` before release.

A record can also name an illustration with `figure.image`, `figure.alt`, `figure.caption`, and the supporting PDF page in `figure.sourcePage`. The illustration appears on that paper's detail page and links to its source. The eight filter sets in the current illustrated record reproduce Table 2 of that PDF.

The browser needs only the generated HTML, CSS, JavaScript, images, PDFs and proof files. All links work under the existing GitHub Pages repository path.
