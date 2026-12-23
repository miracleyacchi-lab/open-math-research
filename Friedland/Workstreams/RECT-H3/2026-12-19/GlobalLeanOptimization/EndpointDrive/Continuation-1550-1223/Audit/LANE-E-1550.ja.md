# a=4 wide paired-only / 1550 継続作業
開始15:50 JST (2026-12-23)。現行 P50/Q は変更なし。前回通常偶奇・狭幅・c15/c17・元 §6.11 pencil frame を固定。旧幅の全称、真top usual GridSpan、公式 cut の再受理を行っていない。
今回対象は V24 §6.17–24（原PDF pp.37–43）、paired δ>0 のみ。数学の目標は Strict 4 b c、scopeAfterFiveM181140 4 b c、10≤b、Paired1225 b c から GridSpan 4 b c (expected 4 b c) を無条件に返すこと。この枝には元同一商の実両接行列を供給しなければならない。単根補間の流用・各点の数値満階数・個別新規cutを行わない。
制約: Lean4.33.1 -j1 -M3350, warningAsError, strict/audit 22s, K 17s, 単一dispatcher 2159, MemAvailable床4450000KiB, propext/Classical.choice/Quot.sound のみ。親承認の−2665、実最終鎖6件−2675を利用。親のみGit。P50/mainの変更なし。

## 受理済み実入力の実質
- §6.17: 同傾きの二次差列 FourPairedCross1550 は同じ物理 M と N で、M dep=0、N depは速度差⊗同じ元y,z。weightの非零、leave-one全射と pairedY1520, pairedIndex1520 の同じ実ロスター。FourPairedBase1520 は実conormalのpair消滅、own-slope関係、独自partner軸以外の全own座標消滅を導出。
- §6.18–20: q=1でW内2δ座標、q≥2で左対角(q−1)行の半容量が足りることと、それぞれ実位置の埋込み (Slots,RightSlots)。同じ値の根でも別座標の対角因子として image を証明。任意の実Mの q/q+1 列degree、非零leading、定数I から weighted degree 読み戻し、前後carry（q+1またはq+2）、原区間係数への実消費 (FullCarry)。末尾δ座標の支えとζ_sの制限単射を仮定した場合に同じ末尾列を零とする実tail検査。
- 全root roster、paired left covectors と original i_s/j_s、実 P1/P2、逆側rank a0、α_s の共同供給はまだ完了していない。既存 paired-only 同値は無条件GridSpanではない。新規公式cut=0。
- 正確な未供給と再開位置は PAIRED-REMAINING.ja.md。受理宣言の正確な型は TYPES.ja.md と各 source。各実測/入力SHA/原ログは METRICS-1550.tsv、TICKETS-1550.tsv、REPLAY-1550.json、SOURCE-SHA256SUMS、FINAL-DAG.tsv。失敗/未起動と受理を別管理。 
## 16:13 actual product 受理
PairedProduct-r2 / paired_product_image1550: 互いに異なる因子間根、各対角座標内で単根（別座標間は重複可）、非零係数、中央Bのdet=β∏(X−t)、中央tの単純性、各L/B/R実評価点で f(t)∈im M(t) を全て仮定し、実 L*B*R の polynomial image ∃g,(L*B*R).mulVec g=f を証明。中央Bのみ既受理単根imageで除算、L/Rは座標別に因子を払う。これはV24重根での「像検査が十分」の実出口。物理標点側で全仮定を供給する工程は未了。strict2.701/audit2.468/K6.745s。object SHA 8962847e…、完全SHAはreceipt。 
16:14:41 PairedRootTests-r2 正式受理。重根の各左covectorを前置可逆因子A⁻¹の別行として検査する実image iff。strict2.728/audit2.693/K6.424。q=1のtail adjugate非零（PairedScale）は未起動のまま保存。DiagDegree-r1 は係数0を eval 0 へ正しく変換済み、積の eval_prod 不足で型失敗、r2 source のみ用意。Chain-r1 は exact extra ζ_s と dotProduct の末尾テストを実消費する修正版、未検証なら次回使用。

## 16:15 停止時点の封印
新規全検証受理 18対。純strict/audit/K=[57.998, 39.428, 116.185]秒、peak RSS=[2598400, 2557324, 2258876] KiB。実行中票は変更せず、未起動のみwithdrawn。待機イベント・失敗・未起動は TICKETS-1550.tsv/FINAL-STATES.tsv に分離。新規無条件GridSpan=0、公式cut=0。実残存a4 wide paired-only は未閉鎖。

受理オブジェクトSHA一覧（完全、対応source・logは receipt）：
- PairedBase/FourPairedBase1520.accepted: eed00f459ae224291df82de70dc0a575a2cd175d99fe11f8d5df1430581ff6f0
- PairedCarry/FourPairedCarry1550.accepted: 51aa0f9e11c486def96f08f45d81592773e7646836f17720890d338cdcd3dbf0
- PairedCross-r1/FourPairedCross1550.accepted: 23b5106b1b37353bba3c4f7d077fee20c2fadf7c7ca0fa6a066dcb2d59b4c271
- PairedDiag-r2/FourPairedDiag1550.accepted: 870bb3b30116be9af0eebe0a5531bd3cce55e956d88b67d6e3c0f24e3d35ade2
- PairedFullCarry/FourPairedFullCarry1550.accepted: 1ea41693dbb4223c53cb896a39e9a8daa325188a70de005b2614f56ffc74fd6b
- PairedLeading-r1/FourPairedLeading1550.accepted: be3e253a9701ab3e7e9d37797f33eeedd59290f0348001177a77cd1b9c27c125
- PairedLeaveOne-r1/FourPairedLeaveOne1520.accepted: 0e182233cd71804e410410c14decb1fce336bd9676a37bd8b45f90a11a3b2001
- PairedMarkedFrame/FourPairedMarkedFrame1520.accepted: 9143499f76f76f0392c1e77dfb014843d4518c3ffa340e299fec3c583f7839c8
- PairedOwnSupport-r2/FourPairedOwnSupport1520.accepted: 53fc244a3d5bf2310afed126b6e017a622e6e28ecba4c2695600edd898b89d34
- PairedProduct-r2/FourPairedProduct1550.accepted: 8962847e494e284ec1e510ecc17ffb37e77cc8b84c820e13619924e6fe6c9539
- PairedReciprocal-r1/FourPairedReciprocal1550.accepted: 0a928f137608e1575c4af3ef6b20066ba2c7e21609be7bd299923e290dd3e1fd
- PairedRightSlots/FourPairedRightSlots1550.accepted: 6e96230d43d721c4b9c25bc06317929a2d106887ce0f534cc2a3b194cc72a728
- PairedRootBudget-r1/FourPairedRootBudget1550.accepted: 56e13c3fc09a2ee0f8928d6eb603f71c3b22d6f3b208639e1a4caac5299de621
- PairedRootTests-r2/FourPairedRootTests1550.accepted: 5bd430474cdb857764ca75a9fff0e220d1bf7cc5b760aead006d2fb6d18dd8d6
- PairedRoster-r2/FourPairedRoster1520.accepted: 6b531338d08732ca8bc167fae69305174c6d0a037130f87a6d416d655fbad04b
- PairedSlots-r2/FourPairedSlots1550.accepted: ce92e61fd1cc18ae47193fc3478384c3c3d88cbc3825d6e95df6873162bdf37a
- PairedTail-r2/FourPairedTail1550.accepted: d2ec337935a68fb519e105d3b555e2a2f1c6fb6dbfee4360ef9fc20772231ecb
- PairedWeight-r1/FourPairedWeight1520.accepted: 27d5b9de356002471205fccd3097308cf09fa08002e843b1151edc6f5961fc18

現未供給は PAIRED-REMAINING.ja.md、最短再開は FINAL-DAG.tsv（未起動修正版から、同型失敗や合格再走禁止）。Gitへの保存は親のみ。
