# 第3版 証拠・ギャップ索引

## 新しく型を照合した既存端点
同梱の `TYPES-v3.ja.md` は Git blob/SHA 固定でソース本文の宣言ヘッダを抽出する。`types_extract.py` は抽出方法。別ビルドや検証はしていない。版一致の射影を優先し、名が同じだけの別ファイルは L/K を継承させない。

| 端点 | 確認できた根拠・扱い |
|---|---|
| ProjectedLift/ProjectedTangent/SmallModGrid | LeanLowMemory の frontend と capsule。`grid_of_mod_projected_tangent_of_modulus_le` を先に試す。追加の実標点構成なし。 |
| CenteredCyclicNumeric | 2026-12-18 ExactChart/Checked、source sha256 a7446767dff0ac9fde3351e30725253e5105a49b3e6645111fbbaef5d3462676、kernel receipt sha256 a8357854b24df7466c3bdc72b8bd80fd4acfa5ac610edeca6b9470bd6b953b50。これは数値仮定つきであり 28,335 の成立ではない。 |
| Centered の既存実証人 | CenteredUniformCatalog 152、CenteredNonuniformCatalog145 15、CenteredOverlayCatalog146 718（688+30）と CenteredTightFinal146 の別1形式。四つは (a,b,c) で排反。既存カタログの独立記録と照合。すべて非二次の負の paired 枝。 |
| ProjectiveDominantAfterRadials108 ↔ 142 | _of_P/_of_cuts の ProjectiveDescended の最後の成分が 142 の hDense と同じ型。geometry tail と ExactChart/Checked に各 kernel receipt。ラベルの一致と数値容量は別に示す。 |
| CoreFanPointwisePhysicalUpper566、HigherSameRealizedCharge143 | checked linear endpoint。143 の既存 strict 13.146秒/2,521,460 KiB、独立 4.219秒/2,167,608 KiB。記録・旗の実データは入力。 |
| Eleven へ移せる既存 294/351/297/549 | actual maximal literal から normalized Gale max を移し、ordinary support lift へ。full support の551 と一般の support は分ける。同一実標点/ラベルへのアダプタと w>0 descent は別の数学。 |
| WideAllThird35.denominator_le_four | blob d6538010554e45b545fe31361744021e5ed52f8f、sha256 d96c02cfff61a3f3d73d4270848853c0762063308e4b4bcc9a69a03085161957、独立 low35.kernel.log に exit0 32.57秒／2,587,220 KiB（4モジュール合計）。source/import 全鎖との同一性未確定なので K*。 |
| UniformGlobal.long_of_either_divides / Early45Terminal.strict_through_sixth | 実終端は存在するが当該独立 K の pin 未確認。前者 blob a7560f170d2baedb6930c9511b84ca438cfba020（Strict、L≤c、a∣r または b∣r）、後者 8b931abcffc1dfc50d8f1f73e5609bb3619c1e0b（E≤L+6）。K済みのより狭い代替と重ねて数えない。 |

## 全履歴候補の扱い
Phase2 の1,056は6,260 blob の文字列候補。v3 では主要入口の型全文・source blob・import をリンクで固定し、`header_audit.py` にコメントを除いたヘッダ＋相対 import＋近傍ログの追加監査を用意した。これは Lean parser でなく、結果型に同じ単語が出るだけの def や conditional proof が含まれ、alias/pattern も取りこぼす。全1,056候補のカーネルレベル照合完了ではない。
 
次の信頼昇格は宣言ごとに (blob, 完全修飾名, 結論の役割, 仮定, imports の pin, 実行 log と exit) で記録。`DIRECT_NUMERIC`（実終端、追加は数値条件のみ）、`DIRECT_POINT`、`CONDITIONAL_GEOMETRY`、`ADAPTER`、`NEGATIVE_TEST`、`OUTSIDE_SCOPE` を分ける。ログだけで V を更新しない。複数 archive に同名モジュールが有るときは basename 一致ではなく推移的 source pin 必須。

## 未取得・未完成と差替え手順
- **ElevenUpperFlankStepB1.lean / ElevenGaleRestrictedDifferential.lean / ElevenGaleSupportDifferential.lean**：第2版で確認した別チャットの候補。B1の本文は読めるが公開 pin／統合コンパイル／独立ログがない。RestrictedDifferentialの完全な依存セットは回収できず、SupportDifferential の出力は途切れとコメントで災害条件を確認。必要なのは同一実点からの `generic_dualGale_of_markMatrix` または normalized Γ が一致する証明と実降下、または既存351/294へ等式で接続する adapter。別の Γ の rank を足さない。非公開本文・リンクはこの公開索引に載せない。
- **Eleven B2Completion / ElevenGaleCorrectedKernelCurve.lean**：草稿での fixed-support onto は反例がある（PLAN第6節）。必要なのは `actual_support_rank297` の具体化と hSupport/same-point readback、または directly reduced S の証人。この後者が来れば微分の依存を外す。
- **CENTERED**：幾何の不在ではなく、`checkedPaperMasks_complete` に相当する finite predicate の完全性、全隣接 cap、mask weight から demand への実読戻しが未統合。`Plan.grid_of_numerical_masks` に実引数を渡した一様証明が正式な差替え点。
- **BRAID**：既存ログが証明するのは数値 classifier。三型で共通の実列組合せの読み戻し、かつ各型 guard に対する `lift_normalized_minor` の hrows/hzero が差替え点。非零開だけを抽象的に仮定する proof は不可。
- **UPPER47/CORE_FANS/largeFirst**：型付きの actual support/record/jet phase の一部の実証明が残る。rank sandwich や支払いの線形代数は既存へ接続可能だが、実同時配置の証人がないと未完。PROJECTIVE hDense は108から埋まるのでこの「未取得」リストの稠密性項目から除外。残るのは numeric selector と actual same-fibre charge。
 
取得後は第1・第2版や selector を上書きしない。入口型→実 source pin→matching replay→対象スコープの順で照合。真の端点のみ新しい V に登録。同臨界階数右端は元スコープで維持して交差を取り直す。公式提出は行わない。


## v3 字句監査の再現値

固定6版の6,260 blobを走査し、本スクリプト上の見かけの署名2,258件／1,059 blob、近傍ログファイル名候補あり1,701件、同名の異なる import blob があり得る59署名。第2版1,056とは用語・フィルタが違い、増減は成果数ではない。全TSVは **研究リポジトリで python header_audit.py > headers.tsv** で生成可能。ここには最終証明への主要入口のみを抜き出した terminal-header-index-v3.tsv を付けた。全候補の型の elaboration・ログの対応が完了した意味ではない。
