# Build the offline rectangular H3 reader

The reader includes the strict 13-branch master proof, its chapters, all proof-document references automatically resolved in this pass, and a replay companion. It does not make a new claim that archived local proofs have been independently rederived or all replayed. GitHub URLs to historical commits, ledgers, and the official problem are provenance, not instructions or external runtime assets.

For reproduction copy this directory to a clean writable working directory; use Python with lxml and pandoc, and a local copy of the research repository with the fixed commits present. Set `H3_CHECKOUT` to the absolute path of that repository. The collector asks Git for unavailable reachable blobs when necessary; the resulting HTML and archive need no network. The output includes browser-native MathML and text, not live scripts or fetched fonts. The digest in ARTIFACTS.sha256 describes the delivered copies; output bytes can depend on Pandoc, lxml, and ZIP metadata versions.

```sh
export H3_CHECKOUT=/path/to/open-math-research
python3 collect.py
python3 render.py
```

Unzip the companion file and run `python3 verify_bundle.py` to check the archived sources, rather than to re-prove the mathematical claims. See REPLAY.ja.md for how to read and reproduce the components.
