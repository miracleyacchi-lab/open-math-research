# 正方形 H2 の証明書から親定理まで

対象は `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2`。長方形 H2 の分割案とは別に扱う。

[SeedAssembly.lean](../integration/SeedAssembly.lean) の `square_from_compact` は、各添字について `compactCheck` を要求する。この仮定を外すには、[既存の順序](pending61.csv) の各組について次の証明をつなぐ。

1. [テンプレートの比較](plane_compare.py) では選んだ行を長さ a のベクトルと短い平面成分に分ける。[局所証明](panel_source.py) では種からの係数の一致を示し、選んだ境界と中心のそれぞれについて、桁上がりのない積の比較から元の接行列の成分を復元する。局所境界の右逆と2種類のシューア積の検査結果を使う。
2. [核のブロック](scatter_rows.py) は、ラベルごとにピボット部分と単位ベクトルを加えた列で作る。選択した行をこの列が消すことを [制限の積](restrict_pages.py) とは独立に検査する。制限の積の全件合格だけでは、ラベル対応や右逆は確定しない。
3. [重み付け](weight_source.py) は、自由座標のうち同じラベルを持つ列をまとめて選択する。ラベルごとの重みは元の種 173 から求める。最終的な正方行列の成分の一致と、同じ整数配列で検証済みの右逆を結び付ける。
4. [各組の接続](closing_source.py) は行の順序、自由座標、部分行列、個々の証明を含む `SeedRecord` の存在証明を生成する。これに `record_closes` を適用する。小さな検査環境で使った `PanelBase` と `TWeight` は親定理には使用しない。

## 研究版の検証手順

`H2Integration` の下で実行する。WORK は Lean のプロジェクトファイルと検証済み数値モジュールを展開した作業ディレクトリとする。`Scatter.json`、`Restrict.json` と対応する数値原稿も使用する。検査用の一部の定義だけを含んだ軽量テストと本番の import は混在させない。

```bash
python3 -B finite/finish_square.py "$WORK" --index-only
python3 -B finite/verify_panels.py "$WORK" 8_33
python3 -B finite/verify_panels.py "$WORK" all
python3 -B finite/finish_square.py "$WORK"
```

最初のコマンドは寸法と種を含めた61組の順序の照合のみ。個別のビルドには `PanelSound`、`WeightProof`、`SeedRecord`、`SeedClosing` のプロジェクト版と数値の証明済みモジュールが必要になる。`verify_panels.py` はソースとプロジェクト内の依存関係、生成物、ログのハッシュ、一致するカーネル検査記録を調べて再利用する。計算の途中で一致しない記録は成功として数えない。最後のコマンドは61組の記録がそろうまで停止する。親定理の生成だけで公式チェッカー通過とはみなさない。

大きな import を繰り返す負担がある場合、[assemble_case.py](assemble_case.py) で `PanelSound` の後の同一の証明を1組分の原稿にまとめられる。複数の組をまとめるときは同じ補題の重複に注意する。
