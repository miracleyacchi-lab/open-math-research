# 中央 X.2 実入力・0615

## 受理（06:50 JST 最終確認時点）
8 source/object の strict / audit / independent K の完全受理。全 receipt SHA256 を検査した。純時間：strict 35.350 s、audit 13.914 s、K 67.402 s、ピーク RSS は順に 2881640, 2465088, 2215288 KiB。13 dispatch のうち5は型・lint failure、時間停止なし。詳細原ログ・SHA は ACCEPTED-0615.tsv、DISPATCH-0615.jsonl と Tickets。現行の数学条件を緩めず、旧受理物再検査なし。単一 dispatcher の資源制約を保持。

* `x2_original_chart_labels0534`: (74) 実整数 ledger より一つの canonical B,Q,T と e/star、固定 eZ。T は rem=0 iff unmarked、rem>0 iff T に原標識。一律対応。
* `x2_mixed_full_owner_projection0615`: 同一 raw point で fullY injective、actual ambient Uu、および Ug⊔Uu=top から、受信 g 以外（primary i を含む）の actual quotient P∘nativeFullY onto。basic の onto と混同しない。
* `x2_original_extra_roster_capacity0615`: 互いに異なる g,p,i,j。basic は g,p,i を除外、extra は g,p,j を除外、i の extra は Q のみ。全通常所有者の T も含む。正確な `basic.card+extra.card+pc i+eps i+q j+eps j=R−M g−M p` より、原(75) δ=R−M g−M p−pc i−eps i−q j−eps j−σ なら δ≤basic.card+extra.card。extra のベクトルは任意のものではなく actual full owner deformation を必要とする。
* `x2_actual_full_owner_rank_generic0615`: 上記実所有者 injection と全 pair top を元 raw の有限非零多項式で共通 Generic 化。
* `x2_common_marked_ledger_atlas0615`, `x2_common_marked_family_point0615`: 原(74),(78),X1、短枝、basic-sufficient、marked i,j・unpointed g、六 distinct の実条件を満たす有限受信族に対して、一つの e/star/eZ と一つの original complex raw t で全受信の実行列 span=top。SY と selected labels は受信ごとに固定してから共通点を選ぶ。全受信族には条件が不足。
* `x2_physical_shift_layout0615`, `x2_shift_collision_exact0615`: 実 G(u)=u+k、2≤k、k+3≤a、a≥7。六 distinct に必要な追加の三条件 2k,2k+1,2k+2≠a。実 p は finRotate.symm g であり、k=2 の場合のみ旧 idx2 と一致。衝突を geometry failure とは判定しない。

## 実 short / basic-insufficient の原入力消費（06:50 JST 両検証 accepted）
Hall 担当の actual residual carry `x2_native_residual_carry0615` と `x2_actual_marked_short_full_exit0615` R2 を実消費した。
* `RectangularH3.X2.x2_actual_marked_short_full_original0615` (OriginalFull0/X2ActualMarkedShortFullOriginal0615.lean)
* source SHA256 e29ad0d7b4aeeede0e347257a49d16d389cbdb21d40ba219e47878f690ecb487; olean 6b93847c61d41e94f2f6b64f78f9a42de2fa97d49429a93a1e969902d9b12f2b; strict log 4853d1ef6f8565510711ca8d9917524f8402dcdbca869b6ac96ef8f89a52a6ec; K log d4ab326563e191f648c491126d2fed2623712f224c6055f89eba1496e146b0ad。strict10.519s/2881640 KiB、audit2.138s/2465088、独立4.183s/2215288、標準3公理。
* 原(74),(78)、X1、(75) δ=R−M_g−M_p−pc_i−eps_i−q_j−eps_j−σ を実消費して旧 basic-only 条件 δ≤basic.card を除去。任意の残余ベクトルではなく元 raw 中の actual full owner cofactor deformation を使う。
* 出力は ∃actual SY,t,hPivot,s⊆original basic roster,se⊆original free Q⊕T roster, normalizedPhysicalRow の `span ℂ (Set.range (nativeFixedBasicMat0534 R i j s).col) ⊔ span ℂ (Set.range (fun l:se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2))) = ⊤`。同じ e,star,eZ と元 six-label marked i,j; unpointed g; short の条件。完全型は受理 source にあり。
* これを同じ original raw 上の fixed s/se Generic にする `OriginalFullGenericDraftR1/X2ActualMarkedShortFullOriginalGeneric0615.lean` (source SHA256 37e6eac8ff6c75bf54e3d2b70f8134e4983ac87c70c706d6addfe67ef6da9415) は Hall の NativeFixedFullRank0615 / MixedFixedFullGeneric0615 の未受理依存を待つ。今回の追加起動なし。
* Exact first-provider manifest `ActualFullOverlay-MANIFEST.tsv`、3242候補 (候補総数であり実到達数ではない)、`ActualFullOverlay-LP.txt`。Hall R2 の source/object/strict/K SHA を確認後、唯一の dispatcher で root 許可の -1540 一件を実行。
 
## 未閉鎖
実短枝 full-exit Generic 化と全 receiver Generic、starless j、starless i、pointed g、六ラベル衝突、長枝、境界範囲、最終同一 M,d,L と h0/hRead/hGuard0/hD/hDiag/hOff/hLocal。詳細 BRANCH-0615.tsv。`BranchLedger0` は原(75) の pc+eps を厳密に区別し、raw rem=0 と native r=d を混同せず core subtraction を修正する候補で未受理。`StarlessJNative1`, `ThirdRoom0`, `CommonShiftFamilyDraft` は未起動。既定 4 certificate / 1 Hall/roster 共有順守。

**新規無条件 GridSpan=0、公式 cut=0。** 実 P33 からの X.2 全残存領域は閉じていない。個別局所存在と同一 raw の全支配性を混同しない。
