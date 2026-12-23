# E / a=4 V24 6.11–24, 2026-12-23 15:20 stage

## 無条件の実出口
普通偶数枝と普通均衡奇数枝の無条件 GridSpan 領域定理を完成。
root schedule 存在の重い複合定理を同形再試験せず、独立した根ロスターと実幾何に分け、最終消費で初めて合成した。元 M,V,N の具体的同一性を保ち MV=0・[M,NV] 全射・WidthStep.first_order_surjective1302・実 tangentMatrix x+λp 全射・grid_of_complex に接続。根や rank の供給仮定は残っていない。

RectangularH3.Four.V24.ordinary_even_grid1442 :
theorem ordinary_even_grid1442 {b c m D k l:ℕ}
    (hD:0<D) (hk:D+2≤k) (hb:b=k+D) (hm:m=b+D) (hc:c=m+l)
    (hl:0<l) (hlm:l≤m) (hcap:k*l≤(D+2)*m) : GridSpan 4 b c (2*m)

RectangularH3.Four.V24.ordinary_odd_grid1442 :
theorem ordinary_odd_grid1442 {b c m D k l:ℕ}
    (hD:0<D) (hk:D+2≤k) (hb:b=k+D+1) (hm:m=b+D) (hc:c=m+1+l)
    (hl:0<l) (hlm:l≤m) (hcap:k*l≤(D+2)*m)
    (hcap':(k+1)*(l+1)≤(D+3)*(m+1)) : GridSpan 4 b c (2*m+1)

一般二側型は同一 source の ordinary_two_side_grid1442。
OrdinaryFinal-r1/FourOrdinaryFinal1520.lean SHA256 cd3bb33cbffe6f8ea6ea716954b85c287a541f85cdd4988ecd0c802deb23ebb0。
object SHA256 096fe290e3e6de4161f103ddabf4897427783bfa24d1a570224fc64ee7ee6883。
strict4.235s/3269864 KiB, audit3.060s/3229492 KiB, K14.452s/2890388 KiB、標準3公理のみ。source/receipt/log は同ディレクトリ。

Scope-free さらに強い普通長幅出口
RectangularH3.Four.V24.four_long_ordinary_grid1520 :
theorem four_long_ordinary_grid1520 {b c:ℕ} (hs:Strict 4 b c)
    (hb:10≤b) (hlong:b+4≤c) (hNP:¬Paired1225 b c) :
    GridSpan 4 b c (expected 4 b c)
既受理整数予算・奇数区分・容量から上の実 GridSpan を直接消費。Paired1225 の補集合のみ、P50 定義に依存しない。LongOrdinary/FourLongOrdinary1520.lean SHA256 7a2ecdec577eb3fef2f1d16b408792965eea6ce3c7e82e831ab0aaee9b5f8596、object 9fb101be49f905ecb8a11b9e4310d882782cc09a104517f75ec22f5eb17f9494、strict2.931s/3268340 KiB, audit2.482s/3231052 KiB, K15.703s/2892260 KiB、標準3公理。

P50 direct ordinary consumer 初回 P50Ordinary/FourP50Ordinary1520.lean strict3.695s/audit3.416s、標準3公理、K17.074s pre-replay timeout。未受理。Scope-free 上記定理を分離して正式受理した後、旧予算全体を import しない P50OrdinaryThin/FourP50OrdinaryThin1520.lean を提出。結果は最終記録参照。P50 原本変更なし、公式cut 追加0。paired δ>0 含め全 a4 と誤認しない。c15/c17、b<10 旧受理は凍結、再走0。

## 原物理依存の主要な消費
- root_schedule1520、root_schedule_m1520：真の q*l+v / m 個原標点と一つの t, ζ、whole/contiguous schedule が全 X を消去。root-only 分割成功。
- side_base_read1442：実ターゲットの接空間から自身 z_i 断面零と元 pair 消滅。
- side_witness1442：一つの実 source/receiver/P の literal 全側行列全射。
- side_raw_witness1442、side_raw_distinct1442：元 disjoint label 埋込・同一 raw・kernel correction・共通非零開・global distinct slopes。
- actual_one_side_by_schedule1520：実根ロスターから実 Y,w,P、P2 rank、receiver frame、Same SideRaw の一側Genericを実供給。
- physical_side_zero1442：元 M接列と Nx 依存列の消滅から真の物理二平面制限零。
- FourPhysicalConfig1520 実 x,p,V の原ラベル読戻し・affine identity。physical_dependency_zero1520、physical_full_rank1520 で同じ V の MV=0、[M,NV] 全射を受理。
- tangent_affine_grid1520 と physical_both_sides_grid1442 で first-order 実消費。旧巨大一括 strict22停止及び旧 split strict22停止は再試験せず、具体幾何と affine rank 消費の構造分割で正式受理。
- ordinary_two_side_by_schedules1520：両側の同一 SideRaw Generic 交差、全 slope distinct、実 kernel weights、元実接行列を消費し GridSpan、最後に root_schedule_m を実供給。

## Paired δ>0 (V24 pp37–43 §§6.17–24) は別義務
Paired1225 算術を維持。ordinary 容量条件に δ を無断吸収しない。
- 6.17: M=m−δ 通常組 B0、同じ傾き partner δ、各通常組を一つ外しても B0 span。元接空間から一意の例外 donor z_{i_s} の ann(x_{i_s})⊗b_s* だけを残す。今回の低優先度 exact source は PairedOwnSupport、PairedLeaveOne、PairedRoster、PairedBase。実 dual weight nonzero は PairedWeight、実 marked frame 接続 PairedMarkedFrame。最終状態は FINAL-DAG.tsv。
- 6.18–20: k*l=m(D+2)+δ による短い尾部 δ support、q*l+v=m で重複値を含む同一 m root roster、M0 factorized polynomial matrix の列次数・S leading、二重根の二左核・尾部 δ restriction の独立性、単純極の分母消去。ordinary 単純根定理では未供給。
- 6.21–22: 実 reciprocal correction A0, 先行区間 ε, partner η, tail ρ の分母払い・行正規化・最終非零小行列、元 y_i,w_j,i,partner b_s と同じ P1/P2。元 first-order 2-arm差の実列で末尾 δ を消去。
- 6.23–24: 逆側 P2 rank a0=ceil(n/L′) の制約付き共通開・通常列の第2通常行全射・同じ α_s の N 官能と z_i 座標・余り δ 本独立・B0=intersection ker(α_s P1), b_j∈ker P2 の同一配置共有商・δ 例外 conormal 全消去と真の GridSpan。未供給。
新規個別live、旧一行Gale容量障害、既受理モジュールを再走していない。全 a4 閉鎖・公式全域完成ではない。

### 最新追記 15:37
**P50 の実普通非paired 葉も正式受理した。** 
RectangularH3.Backwards107.four_p50_ordinary_grid1520 {b c:ℕ} (hs:Strict 4 b c)
    (hp:scopeAfterFiveM181140 4 b c) (hb:10≤b)
    (hNP:¬Paired1225 b c) : GridSpan 4 b c (expected 4 b c)
P50OrdinaryThin/FourP50OrdinaryThin1520.lean SHA256 8035b149b4e6fc8d733f49301bd615d025940d02bc8b95eed7a26ba3950ca94d
object 2dac0cb4ec3d58a1a7f6f29b356865cd94cb229208cebb743953f8ec86600020
strict2.809s/3275228 KiB, audit2.707s/3234032 KiB, Kログは同ディレクトリ。標準3公理のみ。先行の同型K停止ではなく実 Scope-free 長幅定理を受理し最小 scope 消費を分離した結果。公式根P50を変更せず、a4全称未完。残る幅≥10 は Paired1225 真枝のみ。

### 15:43 追記
P50OrdinaryThin 独立 K15.770s/2895184KiB exit0。真の Q=ScopeRankTopGuard0711 scopeAfterFiveM181140 の wide a4 early / smallDeficit paired-only iff は QWidePaired/FourQWidePaired1520.lean として実装し提出。b<10 は旧 four_p50_small_grid_direct1302 が Q.1/Q.2 の正確な型で別途受理済みであり、その object は P43–P50 の宣言を再生したため native P50 ScopeOnly と同時 import して同名宣言を混ぜない。今回は wide Q のみを実消費し旧小幅は再証明しない。
PairedOwnSupport-r1、PairedLeaveOne、PairedWeight は低優先度で queue に置いたが、他の最終必須キューを妨げないよう15:43:17未起動のまま withdraw。PairedRoster、PairedBase、PairedMarkedFrame は source のみ、未提出・未検証。これらの数学的証明を合格と数えない。次の paired 実装は実同一配置の original base conormal を先に閉じ、次いで重複根・δ tail。full a4 または公式root終了とはしない。

### 最終追記 15:44
QWidePaired/FourQWidePaired1520 正式受理。
RectangularH3.Backwards107.four_q_early_wide_iff_paired1520 :
(∀ {b c:ℕ}, Strict 4 b c→ScopeRankTopGuard0711 scopeAfterFiveM181140 4 b c→10≤b→c≤L 4 b+4→GridSpan 4 b c (expected 4 b c)) ↔
(∀ {b c:ℕ}, Strict 4 b c→ScopeRankTopGuard0711 scopeAfterFiveM181140 4 b c→10≤b→c≤L 4 b+4→Paired1225 b c→GridSpan 4 b c (expected 4 b c))
RectangularH3.Backwards107.four_q_deficit_wide_iff_paired1520 : 上記同条件で c≤L+4 の代わりに deficit 4 b c≤3*b の実 smallDeficit 葉。
source SHA256 b37baeb3536b315dd1f4a48dd27c7b08f4869986de0301dee86d9fb51eb571a6
object SHA256 ce07d9c385087ada83088b44194fdcf77b9a1a486758dc6da891d1e09a6bc9aa
strict2.866s/3262020 KiB, audit2.971s/3234832 KiB, 独立K合格・標準3公理。旧 b<10 実定理は独立に同葉の必要部分を供給。単一の combined small+wide import ではない。公式cut0。17受理対、追加投入終了。
