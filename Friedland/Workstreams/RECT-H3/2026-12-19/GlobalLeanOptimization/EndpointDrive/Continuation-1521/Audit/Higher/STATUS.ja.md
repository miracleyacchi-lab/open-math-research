# 15:21 HIGHER／固定P：原P37への再接続

- 14:44の実RawOpen→無条件GridSpanとdirect Validは再検証しない。
- `native-higher/HigherWideSqrtScope1828.lean` は新Lean証明やバイナリのファイル名の付け替えではない。受理済み `HigherWideSqrtScope1828Thin1419` を import し、旧名から同じ宣言を見せる新しい境界である。旧源と受理済みThin源の宣言は先頭importを除き同文。旧1854は自ら `valid_higher_wide_sqrt_1828` を宣言するので direct Valid モジュールをこの境界から読ませない。単体の検証と、元の1854・1920・P37が実際に消費する検証は異なる。
- `NATIVE-FIRST-FRONTIERS.tsv`: 12:37原ヘッダ選択の静的比較。P37は17研究先頭欠落のうちHIGHER境界置換で10を棚上げし7が残る。最初の実消費1854は12→2（ThirdGridReceiptBridgeNext＋Case3aRootReduction0848）。1920は14→4（1854の二つに加えThirdOfficialAfterRestored387Ends＋Case3aLocalAbstract0848）。古い選択表での停止点であり、環境の実測や独立走行の成功ではない。実際に後から回収済みかは別照合。
- `held-native/` には1854と1920の原文（変更なし）。元D7と固定P/387が揃うまでは未投入。P37の元公式同値の型・対象域を変えない。
- `FRONTIER.tsv`: 固定P二終端（SchubertFromFixedPMaximum、FinalActual）の先行パス上、新たにバイナリ未配置と判明した57源と選択済み56オブジェクト。依存票57件を `tickets/` に準備し、最初の12件を提出。元ソースは一律不変。ただし `SharedSpineCase3aSchubertFromFixedPMaximum` の1行のimportだけ、既受理の `SharedSpineCase3aSchubertAtLiteralSupportRelink1237` に繋ぐ。これにより対象補題の再証明はしない。
- 固定P同一点の最短直接列は `SharedSpineActualFixedPShiftCounted → SharedSpineActualCase3aHalfwidthQReference → SharedSpineCase3aFixedPLiteralGuard → SharedSpineCase3aFixedPAtOriginalMaximum → SharedSpineCase3aSchubertFromFixedPMaximum → SharedSpineCase3aFinalActual → Case3aLocalAbstract0848`。並列側は受理済みNativeGridと元LiteralWitnesses/NativeJ。固定Pshiftのファイルは原本と同一で、原証明の全バッチguardを削除しない。
- `OLD-ROOT-SOURCE-FRONTIER.tsv`: Case3aRootReduction0848の旧A16連鎖は高欠損数学側とは独立。Fifth0828←Fourth0808＋ThinPart04、以降A16 old wing/古い公式 rootsを要求する。Early PacketFibre経路はscope1300のThirdGridReceiptBridgeNext以降でのみ重なるため、そこで同じ受理済み物体を共有し、独自版を作らない。
- 新規公式除外なし。検証結果は受理票の四ハッシュ照合後だけ追記。Git push、独自Lean／独立K走行なし。

## 実受理：native canonical-name HIGHER 境界
- `HigherWideSqrtScope1828` を厳格4.417秒・2,830,664 KiB、名指し監査2.179秒・2,825,072 KiB、独立5.458秒・2,510,912 KiBで受理。許容3公理。guard保持12.172秒・外部ロック待機0.004秒、dispatcher待機17.992秒（別計測）。
- ソースSHA-256 `a8508d0391062813ef26fc28a3c841a80fed8fd6874e85b319ed49982a2ae46f`、オブジェクト `f67f415643144f52397182b2238c0a2aa655b79abcf3f374d1c05baa7d74c635`。旧オブジェクトのSHA一致ではなく、同じ宣言を既受理構成から供給する独立合格境界。厳格/Kログは `native-higher/`。
- 実消費する宣言：`RectangularH3.Backwards107.higher_wide_sqrt_hit_grid1828 {a b c : ℕ} (hs : Strict a b c) (hh : higherWideSqrtHit1828 a b c) : GridSpan a b c (expected a b c)`。この境界を読んだ1854消費・元P37は未検証。
- `CRITICAL-FIXEDP.tsv` では単なる総数でなく、必要な最長順序を記録：同一shift-countedまで52候補・10段、Schubert最終まで56候補・14段、FinalActualまで57候補・15段。原 `Case3aLocalAbstract0848` をその次の依存待ち票とした。これは既存オブジェクトの利用可能性を基準にした静的値であり、実走後の短縮を妨げない。

## 追加回収：歴史的固定Pの直接証明（15:31以降）
- Git 1248の `Archives/High-final-relink-supplement.tar.gz`（23 blob、SHA-256 `4f416b7d43794756dbd9f8c4894aca66883e0c16823a4fdcef053b662a746a1d`）と1226の `Archives/High-16relinked-objects.tar.gz`（14 blob、SHA-256 `f7bf9e1a3391c275f9daeb9731bdb1d71056dee0302dfade37b58981fbde4182`）を実回収。各 part のGit blobを照合、32旧Leanオブジェクトをソース・strict・Kと四つのreceipt値で全件照合した。後者のソースとログはGit記録から別回収。1159の3種類の下位archiveから7つのPINオブジェクトもSHA照合した。全体は `RECOVERED-1159-CUSTODY.tsv` と各 `parts.tsv` を参照。
- 旧受理 `Case3aLocalAbstract0848Relink1159` のobj SHAは `7fa0d8f6f385540b7839a915040233eb7cdfbad77bd1832235beb3d1eee3a40e`、`Case3aValidMinimum0925Relink1159` は `4878d7d359422edb27a7525717cb709c2301e7befdf7187cef3b7ef1dba91397`。後者だけをP37消費に混ぜることはしない。元 `Case3aLocalStandardMinimum0925` と `Case3aValidMinimum0925` を保持し、欠損した `Case3aLocalAbstract0848` だけを、必要な依存がそろった時に過去同名定理の受理済み変種へ繋ぐ。
- Schubertの1159旧ソースと1237受理版は imports と先頭コメントを除く全文（実際の宣言、証明）が同一。両方の旧オブジェクトを読ませると重複が起き、1159旧版の未使用 `PairDimension` まで復活するため、`high-adapter/SharedSpineCase3aSchubertAtLiteralSupportRelink1159.lean` を既受理1237だけを読む独立した境界として準備。固定P同一点の実際の消費 `actual_case3a_schubert_from_fixedP_maximum` は archived 版を保持し、その宣言は新たに証明しない。
- 旧57モジュール一括再構築は停止。短経路の実静的不足は原名の固定P基盤34件と最上流境界（算術387・旧A16等は別担当）。34の供給票 `shortest-canonical-tickets/`、原ソースのGit blob照合・受理票の元パス `SHORT-CANONICAL-CUSTODY.tsv`、短経路の実依存 `RECOVERED-1159-PLAN.tsv`。先行依存が満たされる10件のみ投入。新しい境界を含む完全な閉包での独立検証はまだ必要で、歴史的検証を現在のP37受理と数えない。

### 受理済み定理型／未解消の最終入力
    RectangularH3.Backwards107.higher_wide_sqrt_hit_grid1828
      {a b c : ℕ} (hs : Strict a b c)
      (hh : higherWideSqrtHit1828 a b c) :
      GridSpan a b c (expected a b c)

    -- 旧receiptは照合済み：新選択閉包での受理ではない
    RectangularH3.Backwards107.case3a_local_grid_abstract_0848
      [IsAlgClosed ℂ] {a b c : ℕ} (hs : Strict a b c)
      (h : sharedSpineCase3aHighHit0848 a b c) :
      GridSpan a b c (expected a b c)

    -- native Case3aLocalStandardMinimum0925 が標準の複素代数閉性を供給し、
    -- canonical Case3aValidMinimum0925 が下記の型を保持する。
    RectangularH3.Backwards107.valid_case3a_high_split_minimum_0925 :
      Valid sharedSpineCase3aHighHit0848

旧archiveの局所Case3a定理は Strict、13≤a、L+10≤E、2E≤3b を満たす領域の高欠損集合用で、wide sqrt係数領域とは置換できない。未供給は決められた原ファイル名34件のオブジェクトと、共通Schubert→元高欠損→既存消費側を実際に一緒に読んだ独立検証。数学的な追加仮定を導入する経路ではない。

### Git内の固定参照
歴史ソース閲覧固定点: `3753132904af88cf5bf045fdf1e0c02e34af32e9`。
- [1248 固定P最終補完の分割原本](https://github.com/miracleyacchi-lab/open-math-research/tree/3753132904af88cf5bf045fdf1e0c02e34af32e9/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-1248/Archives) の `High-final-relink-supplement.tar.gz.part00` ～ `.part22`。
- [1226 固定P前段16オブジェクト](https://github.com/miracleyacchi-lab/open-math-research/tree/3753132904af88cf5bf045fdf1e0c02e34af32e9/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-1226/Archives) の `High-16relinked-objects.tar.gz.part00` ～ `.part13`。[1226原厳格／K・四SHA票](https://github.com/miracleyacchi-lab/open-math-research/tree/3753132904af88cf5bf045fdf1e0c02e34af32e9/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-1226/Replay/High/log)。
- [1159固定PのPIN支援アーカイブ](https://github.com/miracleyacchi-lab/open-math-research/tree/3753132904af88cf5bf045fdf1e0c02e34af32e9/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-1159/Replay/High) の `center-object`、`initial-objects`、`spectrum-object`。
- 34件の過去オブジェクトSHAはいずれも1920旧カーネル選択台帳に載る（`SHORT-CANONICAL-OLD-OBJECT-PINS.tsv`）。台帳のパスは旧作業ディレクトリの出典であり、現在のファイル保有を示さない。
