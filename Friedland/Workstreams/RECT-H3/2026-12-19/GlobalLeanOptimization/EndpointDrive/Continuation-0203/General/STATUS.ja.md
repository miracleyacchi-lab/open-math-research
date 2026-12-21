# 0203 — P35 第2欠損の実残余と GF5 証明書の復元

基準コミットは `1f44feaf9be781705e78ed586bec9787e226d316`。公式起点は `RectangularH3.Backwards107.official_after_fixed_band_0027` で変更なし。

## 現行 P35 の正確な算術残余（厳格＋独立）
```lean
RectangularH3.Backwards107.p35_second_exact_two_0113 {a b c : ℕ} :
  (Strict a b c ∧ scopeAfterBand0027 a b c ∧ Cap scopeAfterBand0027 a b c ∧
    deficit a b c = L a b + 2) ↔ D2P34Candidates0027 a b c
```
`D2P34Candidates0027` は (4,25,66) と (4,27,72) の二点。個別 live/Cap も `d2_42566_live_p35_0113`、`d2_42772_live_p35_0113` で証明した。Strict 5.811 秒・3,259,056 KiB、独立 4.571 秒・2,809,020 KiB。公理は propext, Classical.choice, Quot.sound。これは第2欠損二点の残存証明であって、新規公式除外ではない。`Audit/P35ExactD2AndG290113` に同名の代替経路がある場合、同時 import せず、この復元済み累積 consumer の経路だけを使用。

## (4,25,66;71) GF5 の回復
旧 Wave11 の実行列と既存 factored GF5 健全性を使用。旧原本と既合格公式証明を変更せず、別オーバーレイに欠損 .olean を復元。定義データ10モジュールと Packed5FactoredCore/Sound は別 `Archives/GF5-42566-Data0113.tar.gz`（receipt-only 版は .olean 本体を含まない）。C1 は元の宣言名・型・証明を保った9分割と import-only 合成。Config は元の D の全フィールドを変更せず3分割と同じ D の合成。ファイルごとの strict/kernel metrics、source/object/log hashes は Verified の原 receipt を参照。

`RectangularH3.Packed5.GF5ShardF42566.check_hQS : D.Q * D.S = 1` と `check_hD : D.Donor * D.Bdonor = 1` は元の D に関する直接入力として独立合格済み（Strict 3.626 秒、独立 3.730 秒、標準3公理）。Main proof の C38 は旧環境で Strict 210.875 秒を要したため、将来の同一失敗を避けるべく全36宣言を変更せず18モジュールに分割した。新C38は未検証であり、特に donor の単独行ブロックが資源上限内かは未判定。必要時は同一 relBlock のさらに短い行範囲へ分割する。

## 0134 の実装・検証差分
C38 の donor ブロックは、旧 42772 の既存 `Packed5SparseDonor.donorNatSkip_eq`（宣言は `RectangularH3.Packed5.donorNatSkip_eq`）を再利用し、元の `donorNat` と同一であることを証明してからゼロ項の縮約を避けた。C38Part5 の厳格 5.211 秒・独立 4.104 秒。元の物理点と表示されるブロック等式は不変。実座標 D に対して `GF5ShardF42566ActualRad0134` が hQR/hRad、`GF5ShardF42566ActualVQR0134` が hDonor を、C38 の残りの腕や Math コアに依存せず直接供給する。hHG/hHS は原 C19–37 の事実だけで消費できるよう、Math の元の命題・証明を抽出した。残りの見通しと各受理状況は原 receipt を参照。

`GF5ShardF42566ActualRad0134` は実 D の hQR/hRad：Strict 3.820 秒・2,597,624 KiB、独立 4.064 秒・2,180,972 KiB。`GF5ShardF42566ActualVQR0134` は同一の実 D の hDonor：Strict 3.631 秒・2,597,012 KiB、独立 3.661 秒・2,182,228 KiB。すべて標準3公理。既合格の hQS/hD と合わせて、9入力のうち実5入力が確定。

第2候補 (4,27,72;77) は旧 F42772 の同一原点、同じ D を3分割で復元するソースと、当時の資源が大きい C1/P5–12 の分割、固定入出力 SHA、再開順を用意。GF5-42772 はこの作業枠で新規受理した行だけを成果と数える。旧 archive の成功は新規 strict/K ではない。

公式原点 P35 は新規公式同値が本当に受理されるまで固定。両証人を列挙で集約せず、42566 の実 Grid を消費する一段、および残る 42772 の実 Grid を消費する次段に分ける。正確な `Ends` まで見届ける。

次は残る C の決定論的等式と Math の合成、原座標 `D` の残る hG/hHG/hHS/hOwn、`GF5ShardF42566Grid.exact_grid`、未合格 `OfficialD2FourthAxis425660113` の順。仮定を追加しない。復元済み C を再検証しない。P35 に公式統合できるまでは新規公式除外ゼロ。(4,27,72;77) の旧 GF5 も別証明書であり今回の進捗に数えない。

## 0203 の受理差分
前回の C38 分割16–17及び集約を、元の C38 各宣言型を保って厳格・独立とも受理。所有者集合の残り24積を同じ座標で受理（分割9の一括 Strict 22.086 秒 timeout は分割して解決、失敗ログは保存）。実配置 `D` の以下を無条件で証明済み：
```lean
RectangularH3.Packed5.GF5ShardF42566.check_hHG :
  ∀ i, D.H i * D.G (D.tag (.inl i)) = 0
RectangularH3.Packed5.GF5ShardF42566.check_hHS :
  ∀ i, D.H i * D.Sown i = 1
```
hHG Strict 4.712 秒・2,635,276 KiB、独立 4.516 秒・2,183,164 KiB。hHS Strict 4.188 秒・2,633,328 KiB、独立 4.103 秒・2,183,840 KiB。いずれも標準3公理。固定済み hQR/hRad/hQS/hD/hDonor と合わせて実7/9入力。

実 `hG` は `RectangularH3.Packed5.GF5ShardF42566.check_hG : ∀ t, D.Q * GF5.arm D.X D.Y t = D.G t`、Strict 4.542 秒・2,647,048 KiB、独立 4.347 秒・2,187,828 KiB、標準3公理。C0–56は全て受理済み。
実 `hG` と `hOwn` の consumer は元の全71/66ラベル定義と既存宣言の直接参照のみで構成し、不要な Math0–6 の集約モジュールを現行の合成閉包から除いた。元の数学宣言を変更せず、Mathリプレイは必要な C が実測受理された後、その証明に使われるモジュールから起動する。hG に必要な C51–52 と Math5 系を hOwn より先に優先。最終の実 `GridSpan` は下記の通り合格。最新 P36 公式同値への消費は別候補で実施中であり、この成果物単独では公式除外を主張しない。42772 は基準ソース凍結のまま追加検証を開始していない。

## 無条件の実末端
```lean
RectangularH3.Packed5.GF5ShardF42566.valid : GF5.Valid D
RectangularH3.Packed5.GF5ShardF42566.exact_grid :
  GridSpan 4 25 66 (expected 4 25 66)
```
ここで `expected 4 25 66 = 71`。hOwn は Strict 4.258 秒・2,656,180 KiB／Leanchecker 3.934 秒・2,185,468 KiB。実末端は Strict 3.529 秒・2,603,128 KiB／Leanchecker 4.000 秒・2,191,912 KiB。どちらも propext, Classical.choice, Quot.sound のみ。証明書ハッシュと原ログは `Verified/GF5ShardF42566Grid.accepted` および `Verified/GF5ShardF42566VOwn.accepted` の4個の各入力。現行 P36（`scopeAfterG290203`）の公式切断は別のルートで今から処理。旧P35の冗長な切断検証を行わなかった。42772 の新規証明は未着手。

## Replay
保存 `*.accepted` の SHA256 を照合し、失われたものだけ再開。`replay-group.sh` は Lean 4.33.1、-j1 -M3350、warningAsError、Strict22s、独立leanchecker -v 17s、共有lock、MemAvailable 4450000 KiB を維持。作業区切り時刻の guard は次承認済み作業枠に更新。Exact P35 import では BAND の固定尾部を欠かさない。旧 C の残りは `replay-42566-numeric-split.sh` と `F42566-C1.modules`、`F42566-C38.modules` を使用。Proof 分割元は復元旧 Wave11 F42566 SHA/原本に従う。一般の旧Mathや products を一律再走せず、exact Grid から逆算した閉包のみ使用。 受理済みの連続区間は C0–C56。
