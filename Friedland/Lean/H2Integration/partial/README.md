# 分割提出候補

この4ファイルだけでは、どちらの親 H2 にも未証明の枝が残る。長方形はその後に[全領域を結んだ研究用定理](../integration/RectangularH2.lean)を検証した。[長方形の分割案](../rectangular/README.md)では、ここにある長方形の2ファイルも使用する。

- [reductions](reductions) は正方形と長方形をそれぞれ3つの子に分ける。
- [proofs](proofs) で証明するのは各分割の第1子だけ。正方形では a が 3 または 4 の場合。長方形では隣接幅、商の不一致、または剰余の積が r 以下の場合。
- [静的検査](evidence/batch-lint.txt) の4件は、[固定した版](evidence/manifest.json) の tools/check.sh を --batch-lint-only で実行した。ソースハッシュ、親の定義、ガードの照合を含む。上流の全依存を含む Lean 検査と公式の受理は未確認。

公式リポジトリを同じ版で用意した環境では、python3 check.py を実行すると保存された記録と原稿を照合する。さらにそのリポジトリのパスを引数として渡すと、静的検査を再現する。--lean は所定の formal-conjectures を OMA_FC に設定して使う。--isolated は転記した親定義に対する検査を行う。

### 定義を読み込む再検査

`python3 -B check.py /path/to/open-math-agents --isolated --kernel` で、固定した親命題とガード、2つの分割、各第1子の証明、残件との同値を検査し、生成した6モジュールをそれぞれ leanchecker で再検査する。lean、leanchecker と依存先を検索できる環境で実行する。親命題より上の全モジュールはこの手順ではコンパイルしない。上流ツールでの受理判定は `--lean` による別の検査であり、静的検査と区別する。

[上流の再照合](evidence/upstream_refresh.json) では、`e6d6bdd5e03b1dc794d283491699979cb7b8e8f6` における11個の入力と、固定していた `4a1e3de93ad59298bf613d82bd2a2cd660dd66c1` の入力の Git blob が一致した。追加で確認した `tools/large_proofs.txt` には Friedland の問題はなく、上限は512 KiBのままである。両 H2 の定義本体を照合し、一次分割と第1子の4ファイル、長方形の全26ファイルの静的検査を再実行した。一次分割と第1子のうち長方形の2ファイルは、26ファイルに含まれる。公式の完全検査は別の工程である。
