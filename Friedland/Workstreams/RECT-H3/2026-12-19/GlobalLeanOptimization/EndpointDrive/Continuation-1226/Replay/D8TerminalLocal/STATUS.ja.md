# D8端点・終端選択腕の検証記録

- 元の実接行列 `case3aD8C1104 pairBasis mark436` と選択腕 `selectedArm` が一致した行: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]（11/11行、627係数）。
- 小型の数値パック、マスク、桁境界を合格した行: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]。
- 元のLean表から小型の局所表への文字通りの読み戻しが合格した行: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]。
- 全11行の hArm: 厳格Lean・独立カーネル合格。
- pinned trace の dim61=3・fresh373/374・B60尾部の読み戻し: 厳格Lean・独立カーネル合格。
- 固定 trace の実終端写像の零化: 厳格Lean・独立カーネル合格。
- D8全体・公式除外: 未完成。元の対・全実スライス・先行窓について、物理核同値と実連鎖を供給する必要がある。

各合格宣言の公理監査は propext, Classical.choice, Quot.sound のみ。
以下の秒数は各検証プロセスの実測で、共有ガード待ちを含まない。

| モジュール | Strict s | Strict RSS KiB | K s | K RSS KiB |
|---|---:|---:|---:|---:|
| D8TerminalLocalAllArms | 2.425 | 3122408 | 2.807 | 2704480 |
| D8TerminalLocalArm0 | 4.876 | 3198440 | 3.509 | 2752880 |
| D8TerminalLocalArm1 | 4.756 | 3198624 | 3.589 | 2753540 |
| D8TerminalLocalArm10 | 4.807 | 3195744 | 3.685 | 2748240 |
| D8TerminalLocalArm2 | 5.459 | 3198776 | 3.78 | 2777784 |
| D8TerminalLocalArm3 | 5.255 | 3198464 | 3.738 | 2777912 |
| D8TerminalLocalArm4 | 5.526 | 3198812 | 3.767 | 2777952 |
| D8TerminalLocalArm5 | 5.449 | 3200808 | 3.721 | 2778060 |
| D8TerminalLocalArm6 | 19.889 | 3191596 | 3.829 | 2748724 |
| D8TerminalLocalArm7 | 5.105 | 3196592 | 3.162 | 2773436 |
| D8TerminalLocalArm8 | 5.418 | 3194404 | 3.566 | 2747832 |
| D8TerminalLocalArm9 | 5.258 | 3196104 | 3.561 | 2748168 |
| D8TerminalLocalCheck0 | 3.912 | 3239184 | 4.199 | 2751320 |
| D8TerminalLocalCheck1 | 4.018 | 2076036 | 4.135 | 1717052 |
| D8TerminalLocalCheck10 | 3.935 | 2070588 | 3.746 | 1713300 |
| D8TerminalLocalCheck2 | 3.891 | 2076084 | 3.57 | 1717228 |
| D8TerminalLocalCheck3 | 4.498 | 2073404 | 4.702 | 1716984 |
| D8TerminalLocalCheck4 | 3.97 | 2073864 | 4.09 | 1716584 |
| D8TerminalLocalCheck5 | 5.475 | 2072904 | 5.335 | 1716956 |
| D8TerminalLocalCheck6 | 4.083 | 2075752 | 4.011 | 1717292 |
| D8TerminalLocalCheck7 | 3.881 | 2072588 | 3.833 | 1713712 |
| D8TerminalLocalCheck8 | 3.839 | 2072700 | 3.697 | 1712924 |
| D8TerminalLocalCheck9 | 4.417 | 2072180 | 4.821 | 1713300 |
| D8TerminalLocalStep1226 | 2.377 | 3121872 | 2.81 | 2705356 |
| D8TerminalLocalWords0 | 3.814 | 3118972 | 3.269 | 2698104 |
| D8TerminalLocalWords1 | 4.126 | 3128156 | 3.213 | 2698744 |
| D8TerminalLocalWords10 | 8.099 | 3126032 | 4.055 | 2691984 |
| D8TerminalLocalWords2 | 4.099 | 3127968 | 3.223 | 2698796 |
| D8TerminalLocalWords3 | 4.822 | 3127956 | 3.359 | 2697208 |
| D8TerminalLocalWords4 | 5.268 | 3129596 | 3.754 | 2699984 |
| D8TerminalLocalWords5 | 7.116 | 3125620 | 3.77 | 2697048 |
| D8TerminalLocalWords6 | 6.351 | 3129252 | 3.959 | 2699952 |
| D8TerminalLocalWords7 | 6.551 | 3122824 | 3.645 | 2692300 |
| D8TerminalLocalWords8 | 7.019 | 3126668 | 3.699 | 2691952 |
| D8TerminalLocalWords9 | 7.583 | 3125340 | 3.777 | 2694060 |
| D8TerminalTraceRead1226 | 3.625 | 3155676 | 2.93 | 2697708 |
| D8TerminalTraceZero1226 | 2.659 | 3125144 | 3.078 | 2706700 |
