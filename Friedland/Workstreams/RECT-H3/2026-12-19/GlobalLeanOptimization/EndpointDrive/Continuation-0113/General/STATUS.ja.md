# 0113 — P35 第2欠損の実残余と GF5 証明書の復元

基準コミットは `9955e0005b04189402dd6399c847c97433411d13`。公式起点は `RectangularH3.Backwards107.official_after_fixed_band_0027` で変更なし。

## 現行 P35 の正確な算術残余（厳格＋独立）
```lean
RectangularH3.Backwards107.p35_second_exact_two_0113 {a b c : ℕ} :
  (Strict a b c ∧ scopeAfterBand0027 a b c ∧ Cap scopeAfterBand0027 a b c ∧
    deficit a b c = L a b + 2) ↔ D2P34Candidates0027 a b c
```
`D2P34Candidates0027` は (4,25,66) と (4,27,72) の二点。個別 live/Cap も `d2_42566_live_p35_0113`、`d2_42772_live_p35_0113` で証明した。Strict 5.811 秒・3,259,056 KiB、独立 4.571 秒・2,809,020 KiB。公理は propext, Classical.choice, Quot.sound。これは第2欠損二点の残存証明であって、新規公式除外ではない。`Audit/P35ExactD2AndG290113` に同名の代替経路がある場合、同時 import せず、この復元済み累積 consumer の経路だけを使用。

## (4,25,66;71) GF5 の回復
旧 Wave11 の実行列と既存 factored GF5 健全性を使用。旧原本と既合格公式証明を変更せず、欠損 .olean のみ復元。定義データ10モジュールと Packed5FactoredCore/Sound は別 `Archives/GF5-42566-Data0113.tar.gz`（receipt-only 版は .olean 本体を含まない）。C1 は元の宣言名・型・証明を保った9分割と import-only 合成。Config は元の D の全フィールドを変更せず3分割と同じ D の合成。ファイルごとの strict/kernel metrics、source/object/log hashes は Verified の原 receipt を参照。

`RectangularH3.Packed5.GF5ShardF42566.check_hQS : D.Q * D.S = 1` と `check_hD : D.Donor * D.Bdonor = 1` は元の D に関する直接入力として独立合格済み（Strict 3.626 秒、独立 3.730 秒、標準3公理）。Main proof の C38 は旧環境で Strict 210.875 秒を要したため、将来の同一失敗を避けるべく全36宣言を変更せず18モジュールに分割した。新C38は未検証であり、特に donor の単独行ブロックが資源上限内かは未判定。必要時は同一 relBlock のさらに短い行範囲へ分割する。

次は残る C の決定論的等式と Math の合成、原座標 `D` の残る hG/hQR/hRad/hHG/hHS/hOwn/hDonor、`GF5ShardF42566Grid.exact_grid`、未合格 `OfficialD2FourthAxis425660113` の順。仮定を追加しない。復元済み C を再検証しない。P35 に公式統合できるまでは新規公式除外ゼロ。(4,27,72;77) の旧 GF5 も別証明書であり今回の進捗に数えない。

## Replay
保存 `*.accepted` の SHA256 を照合し、失われたものだけ再開。`replay-group.sh` は Lean 4.33.1、-j1 -M3350、warningAsError、Strict22s、独立leanchecker -v 17s、共有lock、MemAvailable 4450000 KiB を維持。作業区切り時刻の guard は次承認済み作業枠に更新。Exact P35 import では BAND の固定尾部を欠かさない。旧 C の残りは `replay-42566-numeric-split.sh` と `F42566-C1.modules`、`F42566-C38.modules` を使用。Proof 分割元は復元旧 Wave11 F42566 SHA/原本に従う。一般の旧Mathや products を一律再走せず、exact Grid から逆算した閉包のみ使用。 受理済みの連続区間は C0–C14。
