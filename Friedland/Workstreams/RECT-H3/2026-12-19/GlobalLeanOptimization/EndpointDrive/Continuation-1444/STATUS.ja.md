# 長方形H3・2026-12-22 14:44 JST継続
基準 cc54bd6fb64fbff6959596757d545e579cb9d78e。開始時に実ブランチ先頭と照合。
研究ブランチ research/rect-h3-global-lean-plan-20261219 のみに保存。
第4版・統合稿・V24・既受理物を上書きせず、公式提出・PR・CI設定変更なし。

## 公式根
RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
H3Exact ↔ Ends scopeAfterG29D2425660203。
Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)。
P37は変更なし。原P38三宣言、D2/偶数G9/新奇数G9の公式消費は未起動。
無条件GridSpanが新たに成立した枝と、公式除外とは別。今回の公式除外0。
厳格・独立を行っていない公式根について、偽命題・型不成立・今回のOOMとは判定しない。
元P37同値と p37_second_remaining_0203 の実消費を同一祖先Capで行う入口は
OfficialReplay/P37-SMALLEST-CONSUMER.ja.md。D2/偶数の既受理一括消費を再証明しない。
公式目標 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3 は未完。

## 原P37回復
- 原387ではA19B1（7行）とA25B0（7行）の全小葉と集約を受理し、旧オブジェクトSHAに一致。A25B0は測定した新ソースも原受理票と一致。前回のA20B1/B2及び指定された他の原集約は再計算なし。最終の個別受理と集約完了を別計数する。
- SharedSpineActualCharge と SharedSpineCase3aGridFromNativePoint を原ソースで検証、両オブジェクトが旧SHAに一致。後者の厳格5.469秒／2,700,584 KiB、独立7.196秒／2,316,992 KiB、標準3公理。元の実配置仮定を消費する定理であり、Case3a全域を新たに閉じたとの主張ではない。
- 17元入口の逆到達と、旧原依存／別配線の区別を更新。原D7の直前 Case3aRootReduction0848 と A16階段、Case3aLocalAbstract0848 と元fixed-P/Schubert が残る。旧SchubertAtLiteralSupportRelink1237、既合格FiveCoreリリンクを再実行しなかった。新配線を旧バイトと数えない。
- native 387の元7c5913…分類器依存を維持。旧第三橋・古い選択差を検査してから実閉包。元集約→分類器→Closed→公式cut、そして実P37二宣言の消費を順に行う。仮定付き同値では公式根を更新しない。

## 奇数G9
RectangularH3.ThirdG9.g9_odd_wide_grid1444 で現物GridSpan a b c R を新規受理。
奇数需要D、広幅予算、t≥6、通常受け手uが偶数かつ2≤u/2。
元Step Aの同じ割当から全通常ペア・特別受信先・全所有者のマスクが揃い、
同じ原座標で有限非零条件を消費。hRankP/Qや局所全射を新たな仮定にしていない。
厳格7.204秒、2相目独立9.659秒、各ピーク3,316,224／2,815,884 KiB、標準3公理。
RectangularH3.Backwards107.valid_third_g9_odd_wide1444 も受理（厳格3.155秒、独立8.684秒）。
原2点cutからは算術上素であることを原ソースで確認したが、全P37祖先との交差は未検証。
u=0、単独ペア、奇数uの末尾混合、小t、その他不足予算は対象外。
詳細：Audit/ODD-G9-OLD-PURE-INTERSECTION.ja.md。

## HIGHER/FIVECORE
既受理の元幾何を再利用し、同一raw/初期標識/元スロット/元所有者、
正規化実コア、実scalar fibre、RawGSを同じ元の型に結合。
RectangularH3.LowDeficit.higher_actual_t0_raw_open1759 は、許容する埋込み・予算の下、
任意の非零Qについて Nonempty (HigherActualRawGS1732 pa pb vars Q) を供給して受理。
厳格3.956秒、独立5.676秒、標準3公理。
これを実消費する higher_actual_t0_grid1759 → higher_actual_wide_sqrt_grid1759 →
higher_wide_sqrt_hit_grid1828 と、厳密展開した valid_higher_wide_sqrt_1828 を受理。
元D7閉包なしに公式同値は試行しない。上記は既存P37のHIGHER祖先を新閉包で再確立した証人であり、新公式除外ではない。

## 中央X.2と残存13葉
元の制約付きCotype、全Out、同じラベルのW/W′/WCという受け渡しに限定し、
二所有者の旧証人を全所有者に貼り合わせない。元有限行列のcofactor写像で
Next核が指定原列のspanに等しい出口は、元交差次元・元単射・membershipから受理。
全所有者を同時に持つ非空Guard、全H0/Hall、同じM,d,Lのh0/hReadはいずれも未供給。
CENTERED (25,76,157;1166) の祖先Capの受理は維持するが、実P37所属は元58切断を
実消費しておらず未起動。中央/G9以外の13葉を完了と扱わない。
690,042,704組の個別列挙なし。D8/BAND/G29/D2, Pencil/Spare/Matching/CENTEREDの
既受理範囲は再走なし。

## 最終チェックポイント（15:04 JST）
- 387：A19B1・A25B0・A21B0・A22B0 の計30原行・4集約を旧SHAで復元。
  未完集約はA22B1/B2・A23B0・A24B0の4群、31行分。
  A22B1の先頭2行は個別には旧SHA一致なので、未受理の行は29。次はA22B1の残6行。
  原387分類器・Closedの実閉包による公式cut、P37/P38は依然未起動。
- 原アーカイブ探索は前回142木を再走せず、新規920コミットの差分と未探索の固定コンテナを限定確認。
  既受理A27分割の同一バイトなどは得たが、新規欠落を埋める対象の元バイナリは未発見。
  これは全Git・全アーカイブに存在しないとの結論ではない。
- X.2：RectangularH3.X2.x2_cotype_native_hInv1444 が合格
  （厳格4.844秒、独立13.443秒、ピーク2,437,920／2,103,700 KiB）。
  既に真の物理Guardを満たすtを入力に、元ambientを固定した同じraw上でt′を構成し、
  元行列ピボットと実核を保持する。これはGuardの非空性そのものではない。
  actual_rado_maximal_basic1444 は不足時にも min(δ,#基本候補) の独立列を同じH0上で得る。
  同一物理配置の全所有者の非零、残り非基本、真のM,d,Lのh0/hReadは未受理。
- Lean4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、
  -j1 -M3350、warningAsError、厳格/監査22秒、独立17秒、CPU検証ロック単一、
  MemAvailable床4450000 KiB、許容 propext/Classical.choice/Quot.sound のみ。
  受理・失敗・未起動・隔離版のソース照合エラーは別。
  実測はRUN-METRICS.txt、完全ソース型はAudit/KEY-THEOREM-HEADS.lean.txt、
  source/.olean/log SHAと公理監査はMETRICS.tsvおよび各≤3件封印。

実測：受理分の純厳格397.501秒・独立523.525秒・公理監査130.661秒、厳格ピーク
3,319,276 KiB、独立ピーク3,060,148 KiB。イベント開始〜終了1120.856秒。
共有guard保持1107.434秒、前待機0.390秒は別計数。新規63対の封印は証明達成率ではない。
11試行が未受理（例：Scopeを含まない薄いCoverageでValidが未定義、型/依存修正が必要なX.2）、
未起動38と隔離版の候補SHA差1。H3Exact本体は新しい閉包で未起動。
