# 正方形 H2 の検証範囲

対象は `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2`。長方形 H2 は [別の提出案](../../../rectangular/README.md) で扱う。

## 証明済みの接続

[Bundle8_33.lean](Bundle8_33.lean) は本来の `PanelSound` を読み込み、`record_closes` で選択された2枚のテンプレートを `compactCheck 37` に結び付ける。[公理出力](Bundle8_33.txt) は14宣言分。[検証記録](Bundle8_33.json) は同モジュールの型検査と leanchecker の成功と、130個の依存モジュールのソースとオブジェクトの SHA-256 を含む。各依存の再検査状況は [共通の119モジュール](../panel_dependencies.json) と [数値の記録](number_receipts.json) を別に調べる。個別の `verified_8_33` の証明から全61組の結論を導くことはできない。

## 生成された部分と未完了の検証

- [統合原稿のハッシュ](seed_sources.json) は61組の型、種、添字、使用した数値モジュール、各原稿と結合原稿の SHA-256 を記録する。生成する `SquareAfterPanel.lean` は `PanelSound` 以降をまとめた16,724,472バイトの原稿で、最後に個々の定理を `fin_cases` で結び、`square_from_compact all_cases` を適用する。型検査を完了していない。
- [直接読み込む数値原稿](number_sources.json) は641モジュール、合計313,481,523バイト。元証明書からの生成結果であり、元の12,389列を個別に調べる方式は使わない。原稿を生成できてもカーネルの受理は保証されない。
- [数値の検査記録](number_receipts.json) の `verified` は完了済みで、`pending` は再開時に検査を要する。1モジュールには複数のブロックを含む場合があるため、モジュール数、積の数、完了した組の数は異なる。
- 研究版の import を含み、公式の単一ファイル上限を超えている。全61組の検証と、上流の定義の下での提出形への再構成が必要である。

## 再現

[手順](../../../finite/ASSEMBLY.md) に従い、既存の数値原稿と計算記録を保持した状態で、追加の原稿を別ディレクトリへ展開する。全体の証明書は原稿を生成するプログラムと元データから再現する。
