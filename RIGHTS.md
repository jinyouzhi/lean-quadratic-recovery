# Rights and third-party materials

## Preprints

Copyright © 2026 Jin, Youzhi. The author retains copyright in the original text and figures of both preprints, including their TeX sources. All rights reserved, subject to applicable law and the permissions below.

Readers may download and print the preprints for study, cite them and share links to the papers. Please cite the relevant paper by author, title and year. For permission to republish or adapt material beyond what applicable law allows, please [contact the author](README.md).

## Verification materials

Readers may download, compile and run the accompanying Lean proofs and programs locally to check the results and reproduce the examples. No general license to redistribute or relicense the new material is granted. For reproducibility, include the Git commit identifier when citing a particular version of the code.

These statements apply only to the author's own contributions. They do not restrict rights under applicable law, the terms for viewing and forking on GitHub or existing third-party licenses. No exclusive rights are claimed over mathematical results or methods.

## Upstream Lean sources

[Goldbach Proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) distributes the relevant source material under [Apache License 2.0](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b6470e5d2a48ad26c6fb8ae3699cba766249e54e/LICENSE). The license continues to apply to that material, including the upstream portions of adapted files. Copies of the license and source-specific credits accompany both projects.

- **Triangular moments.** [License text](triangular-moments/docs/APACHE-2.0.txt) · [Revisions and changes](triangular-moments/docs/PROVENANCE.md). The real-signal constraints derive from the JT08 problem posed by Amaori. The module `Tools/Windows.lean` adapts definitions and identities from MBR18 by nero-oss.
- **Erasure recovery.** [License text](ow04-certificate/docs/APACHE-2.0.txt) · [Revisions and changes](ow04-certificate/PROVENANCE.md). The 45 unmodified modules in `ow04-certificate/Conjectures/` are listed with their [digests](ow04-certificate/docs/upstream.json). They come from OW01 by the-little-bee and OW04 by bfvx. The OW04 statement and numerical data are reproduced with their sources identified. The `LocalTable/` files document adaptations from OJ04 and earlier work. Original attribution and modification notices have been preserved.

The byline identifies the author of the accompanying preprints. Upstream contributors retain credit for their respective work. No endorsement by those contributors or by the platform is implied.

## Dependencies

Lean, Mathlib and the other packages named by the two Lake manifests are separate dependencies. Their source distributions and build caches are not bundled here. The diagrams are generated from the mathematical examples using the included drawing script.
