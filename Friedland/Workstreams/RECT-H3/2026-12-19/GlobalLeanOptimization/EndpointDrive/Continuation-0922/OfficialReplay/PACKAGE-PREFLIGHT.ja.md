# 固定環境の標準パッケージ側をヘッダから照合
基準は Continuation-0857/OfficialReplay/FinalUnion の P38 候補。P38 の
研究側入口 35 件から先はまだ見えないため、この監査で完全閉包とはしない。

選択済みの直接標準境界 86 個を入り口に、固定された Lean 4.33.1 /
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 の検索順で .olean を
解決し、Lean.readModuleData でヘッダの依存を推移的に追った。
PackageClosure.lean, P38-PACKAGE-ROOTS.txt, P38-PACKAGE-CLOSURE.tsv.gz が
再現入力と結果。最初の起動失敗は外部 time コマンド不在によるもの
（Lean 未起動）。既存 process_metrics.py に切替後、ヘッダ 3,870 個を
読め、欠落・読み込みエラーは 0。純 2.287 s、ピーク 2,033,816 KiB。
共有ロック、4,450,000 KiB 床、-j1 -M3350、22 秒は変更しなかった。
これは標準側の現在知られている到達範囲の静的境界確認であって、
定理本体の厳格検証・独立カーネル・公理監査ではない。追加の研究
オブジェクトが持ち込む新しい標準入力は、閉包成立時に再確認する。
