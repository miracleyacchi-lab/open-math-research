# U2 研究保存版 109

2027年1月2日。無条件の claudeU2Closed の証明はまだありません。最新の範囲・残余・出典は EXTENSION.ja.md、統合定理は work/U2Front109.lean、依存公理は work/U2Front109.log にあります。README.ja.md は基礎版の履歴です。現在の件数は cases109.csv を参照してください。

## 保存内容

- 研究用の U2_20270102_Research109.zip は基礎版と追補を同じ階層にまとめたものです。modules.txt の458モジュールと extra-modules.txt の111モジュールで計569件です。コンパイル記録は .log、leanchecker の記録は .check、使用したコンパイル済みオブジェクトは .olean です。補助定義だけで出力が空の .log もあります。
- GitHub の SourceFront109.zip は追補111件のソースと検査記録です。GitHub 版にはコンパイル済みオブジェクトを含めていません。基礎版のソース一式と合わせて使います。前版の追補60件もここに含まれます。
- 第24稿は base/reference/Friedland-V24.tex、研究用有限表は base/allbounds/complete.csv、公式提出の記録は submit/receipt.json です。base/lean/ 内の旧経路には参照用ソースもあります。対象569件の検査と旧経路の全ソースの再ビルドは範囲が異なります。

## 検査

1. 研究用 ZIP の展開先で bash verify109.sh hash を実行してください。2つの SHA-256 台帳、モジュール順序、全証明の検査記録、有限表と109件の対応、統合ファイルの22個の依存公理出力、既提出原本との一致を検査します。Python 3、sha256sum があれば実行できます。Lean の検証は次の手順です。
2. 既存の Lean 4.33.1 と Mathlib の環境を rt、math、restore に配置した場合、bash verify109.sh replay は主要8モジュールを独立に再検査します。bash verify109.sh all は569モジュールを順に再検査します。いずれも保存済みの .olean を使用します。
3. 別配布のランタイム等から復元する場合は hashes 記載の3ファイルを data/ に置き、保存版の作業用コピーで bash verifyU2.sh restore を実行してください。その後に bash verifyExtra.sh rebuild を実行すると追補も依存順に再ビルドします。途中でログとオブジェクトが更新されるため、保存物の SHA-256 照合は再ビルド前に行います。Lean ランタイム・Mathlib・復元用バイナリの3配布物はこの ZIP に含めていません。

コンパイルは env と runc に記録した警告エラー化、カーネル型検査を有効にする設定で行いました。U2Front109.log に集めた22定理で、確認した依存公理は propext、Classical.choice、Quot.sound の範囲内です。
