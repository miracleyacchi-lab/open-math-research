## Numeric input for the reusable ordinary decoder

`emit_catalog.py REPO A B C` emits a layout, not a proof. It independently
checks the correspondence between each recorded raw tag and the
bank-branch permutation (or the plain unit list). All third labels,
candidate interval owners, and surviving coordinates are in exact
receipt order. No rank calculation is run or accepted by the script.
Use `--receiver G` to emit just one receiver with the shared metadata, for bounded-size Lean verification.

Smoke replays (SHA256 of UTF-8 JSONL stdout):

| (a,b,c) | Seats | SHA256 |
| --- | ---: | --- |
| (16,71,131) | 718 | 623219fc1b69c1fcedd472d0f180ac7bceff5d2ba326573c61f6f76da8a54b96 |
| (17,76,147) | 903 | 84ca42d75345c8e450442bc2ec2f789d6a41af9608359e9c6673dc147d99ebcc |
| (16,78,139) | 722 | 3fb960132fda37584c5bb2ca21c26c6a81c9bbea9d052c30e157f325ffaf3047 |

These are data-only artifacts. In particular the last two do not have
new Lean GridSpan proofs. The exact receipt pin is in README.
