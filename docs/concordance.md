# Source concordance

Brice Pouly, [Arithmetic structure in a complete atlas of power-residue runs below 2^32 : Rabung profiles, Kummer densities, norm dependencies, and local codes](https://doi.org/10.5281/zenodo.23339668). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 7 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `PAPER_EN.pdf`


### `rabung_atlas_v1_publication/paper/PAPER_EN.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 2.1 | 3 | 190–195 | `prop:rabung` |
| Lemma 6.1 | 12 | 862–868 | `lem:sandwich` |
| Proposition 7.1 | 12 | 915–930 | `prop:orbit` |
| Theorem 8.1 | 13 | 988–1001 | `thm:propagation` |
| Proposition 9.1 | 15 | 1125–1129 | `prop:uniformcode` |
| Theorem 10.1 | 18 | 1289–1294 | `thm:norms` |
| Lemma 10.2 | 19 | 1380–1392 | `lem:parityform` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
