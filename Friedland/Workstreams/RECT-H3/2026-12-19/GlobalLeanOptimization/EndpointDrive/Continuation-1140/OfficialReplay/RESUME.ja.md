# P38の再開
基準SHA 8b2c21c2064c404a350c94c470ba198d4af5c85a、研究ブランチ research/rect-h3-global-lean-plan-20261219。
現行正式根は RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203。
Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)。

原P38は Continuation-0857/OfficialReplay/OfficialD242772AfterP370203.lean。
SHA-256: 01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2。
GF5ShardF42772Gridは ffaf01477828a3f954206fe59ca77a85eade53b77df117e58342c23fea3670d1、原.oleanをハッシュ照合で再使用。再証明しない。
2つのimport（OfficialD2AfterG290203、GF5ShardF42772Grid）の依存集合を同一選択順で閉じる。FinalUnionの直接欠けリストと歴史ピンを参照。推移の祖先はFRONTIER-21および各回復の元ソース経路表を参照。いまはP38未起動、先に書き換えず復元する。今回の形式的除外は0件。

選択バイトの複製手順は materialize-selected.py。未完グラフへの通常起動は禁止。空ディレクトリへの部分コピーは --allow-partial が必須、Lean受理ではない。欠落0になったときのみ旧 run-closed.sh と同等の原P38厳格22秒＋独立17秒＋名前付き公理監査へ進む。標準閉包・Lean/Mathlib版は変えない。受理後は最終オブジェクト、再現可能なファイル優先順位、チェックサムmanifest、閉包復元時間をまとめて保存する。

受理する原宣言（RectangularH3.Backwards107名前空間）：
  valid_fixed_d2_42772_0203 : Valid fixedD242772Hit0203
  official_after_g29_and_d2_both_0203 : H3Exact ↔ Ends scopeAfterG29D2Both0203
  no_second_deficit_after_g29_and_d2_both_0203 :
     {a b c : ℕ} → Strict a b c → scopeAfterG29D2Both0203 a b c →
     deficit a b c = L a b + 2 → False
第3宣言の外側Capは不要（Scopeが祖先Capを含む）。全3宣言が受理された後にはじめて、P37からの(4,27,72;77)除外と第2欠損層の空性を有効にする。
