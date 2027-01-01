# U2 第19段　数値条件の統合と格子の直接構成

2027年1月1日。基準は cfa0e574740f62b4102a66e29c5dc03335061cbd。対象は第24版の長方形 H3 のうち U2 だけである。U2 全域の無条件証明は未完。

## 検査した命題

- `U2Jan.S` は 2039 の固定スコープ。元の目標を `Reduction980.secondPort1113 (Reduction980.after1267 U2Jan.S)` として扱った。階数区間の右端、既証明の12条件の否定、hard を残す。
- `U2Jan.no9to11` は 9 ≤ a ≤ 11、b ≥ 70 を除外する。`eight` は a = 8、b ≥ 90 で 650b < 231E、325c < 599L、EightZ.payment の否定を導く。ここで L = a + b − 2、E = ab − expected、d = E − L。
- `U2Jan.estimate` は a ≥ 12、b ≥ 70 について b < 3500、5b ≤ 16a、b ≥ 501 なら 2b < 3a、定理7.4の数値不等式と全ての該当する交差次元列での変数の超過を導く。第17段の未検査ラッパーで使われた方向項を再利用せず、式 (26) と Thm74Core の max(0,1+(r−c)p−rg) を自然数に正しく移した。一般の幾何データからの移行と排除は、この数値定理に含まない。
- `U2Jan.gridMarked` は Strict、501 ≤ b、2b < 3a、E = L+d、15d < L、⌊E/d⌋+7 ≤ d から直接 GridSpan を導く。m = ⌊E/d⌋ として、j=m+4 の条件 j²+2 ≤ E+j に失敗したときは E−md ≤ 13 を使い、j=m+3 として価格を評価し直す。列の必要量には高低2種類の個数を用いた。Hall19.Feasible と実際の Bank29.Feasible の同値性は Iff.rfl である。既存の SmallV89.cut723 と Bank29.apply89 まで接続した。
- `U2Jan.narrow` により上記の大域で残るのは 1 ≤ d−⌊E/d⌋ ≤ 6。`U2Jan.u2_iff` は元の目標を、after1326 における short、central、sevenEdge、diagonal の4区分に同値変形する。区分の独立な証明は別に必要である。FA、FB、FC、公式 H3 は仮定していない。

## 参照資料と再検査

第24版の §§7.11–7.14、7.23–7.26、7.35–7.36、7.54–7.56 および中央域 §8。Friedland-V24.tex の SHA-256 は 786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7。H3_V24_U2_2039.zip の SHA-256 は 75912f038f71aebbd99579c82974648918072bfc29194ba46355fc2b8c910213。Claude_U2_2039_Return.zip の定義展開、stage3、stage5、stage13、stage14 と、Gemini の第15〜18段の独立コアを使用。コア6本の出所は従来の各段で、新規のコードは U2*.lean。第18段の Thm74AlgCore は再検査資料であり、幾何的な移行を証明するものではない。

Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。small 系の既存 olean と JoinedClaudeA〜D、ClaudeR1315 を LEAN_PATH に置き、bash replay.sh を実行する。第19段は ClaudeR1325 と ClaudeR1326 の原証明を取り込んでビルドするため、この2モジュールを重ねて import しないこと。既存の r1329 と統合する場合は第19段ファイルの最初の2節を import ClaudeR1326 に置き換え、同じ small 系で再検査する。乖離のある main 系のオブジェクトは混ぜない。

新規4本と既存独立コア6本の全てについて厳格コンパイルと leanchecker -v が成功した。ログは records/ にある。再検査した範囲はこの10モジュール。古い依存全体に対するゼロからの再コンパイルや公式 H3 の提出は実施していない。
