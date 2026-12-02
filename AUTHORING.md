# Add a paper

The same build publishes the technology directory and its machine-readable catalogue. Each public paper or supplement contributes its article link and the byte lengths and SHA-256 digests of its hosted files. Browser tools are listed in `platform.mjs`. Give each new public tool a unique permanent ID, a working local URL, a product area, and a short description. The read-only interface is described in `openapi.json`; stable IDs are available to clients at `technology.json`.

The publication source is `catalogue.json`. The generated Research landing page, archive, and individual paper pages all read from the same records at build time.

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

The archive automatically lists the newest paper first. To include a paper on the Research landing page, give it a `homeSummary` describing its result and scope in one or two sentences. Selected papers appear in the order of their records in `catalogue.json`. If no papers have a summary, the Research page shows the three latest records.

A record can also name an illustration with `figure.image`, `figure.alt`, `figure.caption`, and the supporting PDF page in `figure.sourcePage`. The illustration appears on that paper's detail page and links to its source. The eight filter sets in the current illustrated record reproduce Table 2 of that PDF.

The browser needs only the generated HTML, CSS, JavaScript, images, PDFs and proof files. All links work under the existing GitHub Pages repository path.
