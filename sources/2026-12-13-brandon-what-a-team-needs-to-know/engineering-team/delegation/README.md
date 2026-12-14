# Synthesizing the cognitive architecture of an engineering team

A Lean 4 research library and runnable laboratory about decisions, evidence and memory in engineering teams.

**Start with [the report](REPORT.md).** Try the [combined architecture study](docs/Architecture.md) or the [pilot worksheet](docs/Pilot.md). The [lab guide](docs/Lab.md) documents all 26 problem types. Browse the [research map](docs/ResearchMap.md), the [original five modules](docs/StartingPoint.md) or the [theorem index](docs/Proofs.md).

## Run one study

Use the pinned Lean 4.19.0 toolchain with Lake. The library and executable require only Lean and its bundled libraries. Run commands from the directory containing this file.

```sh
lake build lab
.lake/build/bin/lab examples/design.json
.lake/build/bin/lab --batch examples/design-present.json examples/design-one-bit.json
.lake/build/bin/lab examples/handoff.json
```

In the first example a live reader and a recovery helper have different access, one source may silently fail and both readers must keep the same promise through future events. The program emits an optimal installation, one action per state, reader-specific instructions, the transition table and two replayed sample histories. All inputs are synthetic. See [the assumptions](docs/Architecture.md) before interpreting “optimal”.

## Reproduce the full verification

Use Python 3.10 or later without optimizations. No additional Python packages are required for verification. The clean option removes the local Lake build output. Omit it for an incremental check.

```sh
python3 scripts/check.py --clean --require-index
lake build lab
python3 scripts/test_lab.py
python3 scripts/test_certify.py
python3 scripts/sensitivity.py
python3 scripts/map.py --check
```

* The [library](Delegation.lean) imports 307 modules. The [checker](scripts/check.py) builds it, runs the [transitive axiom audit](Audit.lean), and checks the theorem index against source locations. The permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`. Regenerate after edits with `python3 scripts/check.py --index` and `python3 scripts/map.py`.
* The [lab tests](scripts/test_lab.py) replay 73 fixtures and generate additional small instances for 22,000 valid inputs in total. They also check 43 invalid inputs. They do not verify native compilation or the JSON layer formally.
* The [certificate tests](scripts/test_certify.py) check the entire returned plan or rejection of nine portfolio and private-team fixtures by ordinary kernel reduction, then require rejection of four deliberately altered outputs. For your own small portfolio or team file, run `python3 scripts/certify.py examples/private-4.json`. A timeout is inconclusive.
* The [sensitivity study](scripts/sensitivity.py) separately runs 173 variants of the combined design. These include every one of the 128 subcatalogs, 21 new joint failure sources on two different menus, two changes of reader permissions and one higher fault bound.
* Exact searches are intended for small abstractions. Several grow exponentially or worse. No external service, credentials, proprietary SDKs or project data are needed to run these studies.

## Navigating the material

The [main question](REPORT.md) grew out of [Nic's RFC 002](https://github.com/nicc/werkin/blob/main/rfcs/rfc_002_what_an_artifact_can_tell_apart.md). The main theoretical results are the claims in the checked definitions. Some general existence results use classical choice. An executable is provided where the chapter gives a computational study. Neither a proof over a finite model nor successful replay on examples validates the model against production reality.

The companion offline HTML edition is a convenient reading copy. Its optional rebuild uses Python `markdown-it-py` 3.x and Node.js with `katex` 0.16.22 available to `require`. After `lake build lab`, run `python3 scripts/book.py`. These rendering dependencies play no role in the verification above. Open the resulting HTML file directly in a modern browser. It embeds the chapters, formulae, source, examples and their recorded lab outputs.

For an optional document-model check with Node.js and `jsdom` 26.x available, run `node scripts/test_book.cjs`. It exercises chapter links, theorem source jumps, example navigation, search and the six chart settings. It does not test typography or pixel layout. The separate four-page field guide and its fillable worksheet can be rebuilt with `python3 scripts/guide.py` using ReportLab 4 and Liberation fonts. The guide's header comments give the font directory option.

The distributed archive includes a SHA-256 manifest at its root. Run `sha256sum --check SHA256SUMS` from the extracted archive root before changing or regenerating any files. The project directory for the commands above is `delegation/`.
