# Power-residue runs, norm dependencies and local codes

Lean 4.37.0-rc2 formalization of [Brice Pouly's atlas](https://doi.org/10.5281/zenodo.23339668). **Partial.** Four numbered results have unconditional proofs in the paper's setting. Three have explicit arithmetic or analytic premises. The proposed [Palomar interface](Challenge.lean) contains 26 statements for a single record. The manuscript is unchanged and no submission has been made.

| Paper | Formal development | Scope |
|---|---|---|
| Proposition 2.1 | [Threshold](ResidueAtlas/Threshold.lean), [Lift](ResidueAtlas/Lift.lean) | Exact threshold and strict van der Waerden bound, including `k = p` |
| Lemma 6.1 | [Threshold](ResidueAtlas/Threshold.lean) | Both surjections are bijective |
| Proposition 7.1 | [Frobenius](ResidueAtlas/Frobenius.lean), [Marked](ResidueAtlas/Marked.lean) | Conditional density and unconditional orbit factor |
| Theorem 8.1 | [Propagation](ResidueAtlas/Propagation.lean), [Continuation](ResidueAtlas/Continuation.lean), [Ordinary](ResidueAtlas/Ordinary.lean), [Witnesses](ResidueAtlas/Witnesses.lean) | Field identities, sharper threshold and both finite examples |
| Proposition 9.1 | [RootCode](ResidueAtlas/RootCode.lean), [Triples](ResidueAtlas/Triples.lean), [Law](ResidueAtlas/Law.lean), [Endpoints](ResidueAtlas/Endpoints.lean) | Unconditional code results, conditional law on prime/root pairs |
| Theorem 10.1 | [Reduction](ResidueAtlas/Reduction.lean), [Diagonal](ResidueAtlas/Diagonal.lean), [NormProofs](ResidueAtlas/NormProofs.lean) | Norm generation under one-sided rank bounds and comparison maps |
| Lemma 10.2 | [Parity](ResidueAtlas/Parity.lean), [FreeBits](ResidueAtlas/FreeBits.lean) | Normal form over any field and binary count |

See the [source concordance](docs/concordance.md), [research log and exact remaining work](docs/findings.md) and [input hashes](docs/source.json). The local calculations do not certify every record in the atlas.

## Reproduce

Use the pinned toolchain and Lake manifest. Install the Lean comparator and its checkers to run the last command.

```sh
lake exe cache get
lake build
python3 scripts/axioms.py --check
lake comparator --paranoid --json
```

The 26 deliberate holes belong exclusively to the independent challenge. [Solution](Solution.lean) imports the proofs through [ResidueAtlas](ResidueAtlas.lean). See the [declaration inventory](docs/axioms.json), [source digests and checks](docs/validation.json), [comparator report](docs/comparator-report.json) and [local Verso rendering check](docs/rendering.json). All checks here are local.

For an independent exact computation, place the pinned PDF and ZIP in `release/` and run the following from the project root using Python 3.11 or later with assertions enabled.

```sh
python3 scripts/check_sources.py release
python3 scripts/audit.py release/rabung_atlas_v1_publication.zip | diff -u docs/audit.json -
```

The generated Lean files are committed. To regenerate them, run `python3 scripts/identities.py`, `python3 scripts/prime_proofs.py`, `python3 scripts/norms.py` and `python3 scripts/code.py release/rabung_atlas_v1_publication.zip`. No archived program is executed by these scripts.

The formalization was prepared with OpenAI Codex (GPT-6) at the author's request. [Apache-2.0](LICENSE) covers the software. The paper and source data retain [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE) for attribution and adaptation details.
