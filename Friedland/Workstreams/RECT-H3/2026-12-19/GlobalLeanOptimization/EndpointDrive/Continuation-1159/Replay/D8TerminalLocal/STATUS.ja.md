# D8端点・終端選択腕の検証記録

- 元の実接行列 `case3aD8C1104 pairBasis mark436` と選択腕 `selectedArm` が一致した行: [0, 1, 2, 3, 4, 5]（6/11行、342係数）。
- 小型の数値パック、マスク、桁境界を合格した行: [0, 1, 2, 3, 4, 5, 6]。
- 元のLean表から小型の局所表への文字通りの読み戻しが合格した行: [0, 1, 2, 3, 4, 5, 6]。
- 全11行の hArm: 未完成。
- D8全体・公式除外: 未完成。fresh373/fresh374、B60の終端尾部、dim61=3と全先行物理carryをこの成果は供給しない。

各合格宣言の公理監査は propext, Classical.choice, Quot.sound のみ。
以下の秒数は各検証プロセスの実測で、共有ガード待ちを含まない。

| モジュール | Strict s | Strict RSS KiB | K s | K RSS KiB |
|---|---:|---:|---:|---:|
| D8TerminalLocalArm0 | 4.876 | 3198440 | 3.509 | 2752880 |
| D8TerminalLocalArm1 | 4.756 | 3198624 | 3.589 | 2753540 |
| D8TerminalLocalArm2 | 5.459 | 3198776 | 3.78 | 2777784 |
| D8TerminalLocalArm3 | 5.255 | 3198464 | 3.738 | 2777912 |
| D8TerminalLocalArm4 | 5.526 | 3198812 | 3.767 | 2777952 |
| D8TerminalLocalArm5 | 5.449 | 3200808 | 3.721 | 2778060 |
| D8TerminalLocalCheck0 | 3.912 | 3239184 | 4.199 | 2751320 |
| D8TerminalLocalCheck1 | 4.018 | 2076036 | 4.135 | 1717052 |
| D8TerminalLocalCheck2 | 3.891 | 2076084 | 3.57 | 1717228 |
| D8TerminalLocalCheck3 | 4.498 | 2073404 | 4.702 | 1716984 |
| D8TerminalLocalCheck4 | 3.97 | 2073864 | 4.09 | 1716584 |
| D8TerminalLocalCheck5 | 5.475 | 2072904 | 5.335 | 1716956 |
| D8TerminalLocalCheck6 | 4.083 | 2075752 | 4.011 | 1717292 |
| D8TerminalLocalWords0 | 3.814 | 3118972 | 3.269 | 2698104 |
| D8TerminalLocalWords1 | 4.126 | 3128156 | 3.213 | 2698744 |
| D8TerminalLocalWords2 | 4.099 | 3127968 | 3.223 | 2698796 |
| D8TerminalLocalWords3 | 4.822 | 3127956 | 3.359 | 2697208 |
| D8TerminalLocalWords4 | 5.268 | 3129596 | 3.754 | 2699984 |
| D8TerminalLocalWords5 | 7.116 | 3125620 | 3.77 | 2697048 |
| D8TerminalLocalWords6 | 6.351 | 3129252 | 3.959 | 2699952 |
