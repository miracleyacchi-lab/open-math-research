# Friedland予想 — 共通研究台帳 / Shared research ledger

初版 2026-12-01 JST。対象：arXiv:0805.3777 Conjecture 5.1、Left to Solve の `Arxiv.0805.3777.isGenericRank_of_le_critical`。**元予想および現在の無限族は未解決。** 自動・手動研究の共通記録。公式提出とは別ブランチ。索引は [friedland-research/README.md](friedland-research/README.md)。

## 1. 正確な対象と進捗区分

- [元問題](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical)、[原論文](https://arxiv.org/abs/0805.3777)。
- 現在の親問題：[R1.H2.R2.H1.R1.H2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2)。7×8×8 を分離した後の残余正方形。
- [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) はその親を H1（全 7×m×m, m≥7、m=8 も含む）と H2（a≠7 の許容正方形）に還元。H2 は 3≤a≤m、m<(a−1)(m−1)、(3,2p+1,2p+1) 除外、a≠5,6,7 を保持。子の正式登録は未確認。
- [正確な提出 Lean ソース](https://github.com/miracleyacchi-lab/open-math-agents/blob/8d17c3c15051e77a943e28d1aa026e2736fbb73d/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.lean)。r=ceil(a m²/(a+2m−2)), D=2a m²+1。固定 x,y,z の各成分は Fin D（0…D−1）。任意の複素テンソル T に対し、複素変分 u,v,w で T_ijk=Σ_t(u_ti y_tj z_tk+x_ti v_tj z_tk+x_ti y_tj w_tk) を満たすこと。一般の数値ランクや別の述語との同一視をしない。

区分: K = Lean カーネル受理の記録あり（条件付きなら K-cond）、L = 公式チェッカーのローカル受理報告、U = 上流マージ確認、M = 紙上証明の記録（独立再検証は別記）、C = 厳密計算の記録、P = 候補／検証待ち、O = 未解決。各記録の範囲を越えて認定しない。今回の初版は既存証拠の読取りであり、新規 Lean 実行ではない。

## 2. 7-slice 正方形系列

### F-001 — 2子還元 (L; upstream O)
PR #169348 は 2026-12-01 時点で open, merged=false。提出 commit 8d17c3c15051e77a943e28d1aa026e2736fbb73d、blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc。PR本文の報告：tools/check.sh exit 0, accepted、95.759秒、peak RSS 6,379,592 KiB。公理 propext, Classical.choice, Quot.sound。初回は既存祖先で fault、再試行成功。提出ソース SHA256 54935d342c3e257c96a28c5c7d0f46ac8dc387c72902fbb94fe91e093ff792c5。これは含意 H1→H2→親の検証で、子の証明ではない。公式CI・リースは別確認。

### F-002 — 有限条件から無限族 (K-cond)
[SevenSquareFamilyClosure.lean](SevenSquareFamilyClosure.lean)、[既存研究記録](SEVEN_SQUARE_SPLIT_STATUS.md)、[CI 46203442290](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203442290)、head 52d95abda6bfebd6c6181cd7f990a7b13ed6d9b9。PRと研究記録によると seven_square_spans_of_seeds / seven_square_bounded_of_seeds は既存 private Spans/Border/Cross/grow に対し、7個の初期・5個の境界条件を仮定して全 m≥7 の結論を導く。条件名: s7,s8,s9,b9,s15,b15,s85,b85,s10,b10,s28,b28。公理は上記3個。12条件の消去は未完了。個別の有限ケースの証明と、この定理の正確な引数型との一致を区別する。

### F-003 — 正確な接続 (P)
[SevenSquareSeedLink.lean](SevenSquareSeedLink.lean)、[SevenSquareCrossStandalone.lean](SevenSquareCrossStandalone.lean)。11/29 記録上、SeedLink と BoundedToPrivateSpans は新規・カーネル確認待ち。既存 closure の CI を流用して受理扱いしない。原 private 定義との完全一致、全12条件の型、境界と有限格子上界を確認。

### F-004 — 有限ケース・境界 (U/C/P 混在)
- [上流 #36794](https://github.com/lefttosolve2/open-math-agents/pull/36794)：7×9 親還元のマージ記録。11/29 記録では5葉と入れ子還元は fork 個別受理、上流提出は未確認。親還元マージ≠全葉証明。
- [CI 46203278306](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203278306)：7,8,11 の有限形式を検査した記録。無限族の全条件とは別。
- [CI 46203214963](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203214963)：7×85 grouped-system 構造定理の受理記録。[46203214970](https://github.com/miracleyacchi-lab/open-math-agents/actions/runs/46203214970)：literal factor-to-grouped matrix 一致は11/29時点 queued、現状未再確認。
- 63分割の7×9計算については旧研究記録を回収し、公式時間制限内の一体検証と分割検証を分けて記録すること。

## 3. 独立した一般化研究（報告ベース）

### F-005 — d=7,11 格子arm直和 (M/C, Lean P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_GRID_ARM_SUM_D7_D11_HANDOFF.md) (blob 030d8b9e4ea21dc50bfbcd37848b0ecf4c449db6)。報告の結論 t≥0: grank_C(9+7t,217+168t,217+168t)=(31+24t)^2 および grank_C(13+11t,781+660t,781+660t)=(71+60t)^2。GF(3) 正確な基底・増分右逆行列、実際の arm map と中心の整合を使う。再現: node diagnostics/certify_grid_d7_d11.mjs --emit-dir /tmp/grid-arm-cert（該当研究ブランチ上）。一般 gluing と証明のCIは同記録では未受理。

### F-006 — 任意奇数 d≥3 の格子構成 (M/C, Lean P)
[証明記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_UNIFORM_ODD_GRID_ARMS_PROOF.md) (blob 903041c9b891409b5763a54354e3908e60b0d61e)。H=(d²−1)/2、a=d+2+dt、g=d+(t+1)H、m=dg、t≥0。pair-pair/cross の非零行列式と同時特殊化、中心付き基底、直和。a+2dg−2=ad²。報告では d=3,5,…,17 の計算監査。検査コード verify_uniform_odd_grid_arms.mjs。独立した有限計算は全 d の Lean 証明ではない。

### F-007 — 偶数格子増分 (M/C, Lean P)
[証明記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-cauchy-grid-increment-20261201/diagnostics/FRIEDLAND_EVEN_GRID_CHECKPOINT.md)。d≥2, t≥1 として a=2+2dt, g=d+t(d²−1), m=dg。報告は標数≠2での明示逆写像・中心付き直和、a+2dg−2=ad²。GF(3),GF(5),GF(101) の有限監査と d=2…40 の再構成を記録。Lean未受理。奇数/偶数構成で各 a≥5 の少なくとも一つの臨界正方形を与えるという紙上の主張は、全 m の証明ではない。

## 4. 未解決課題・優先順位

1. 7-slice H1: 12条件の正確な型一覧を抽出し、個別の証明・検証・公式接続を照合する。境界条件、7×85、偶数系列に注力。有限条件を満たせば closure と接続して H1 を閉じるが、現時点で閉じていない。
2. 原 private Grid と arm 構成の Lean 橋渡し、有限格子への変換、全 m に至る成長法・余剰条件。
3. a≠7 の許容正方形、厳密長方形、その他上流分割の残存仮定。元予想のすべての祖先が閉じるまで完了としない。
4. 失敗経路：有限検査のみから任意 m を推論しない。公式チェッカー時間切れ・祖先 fault・CI未開始・403/404 は数学的反例とも成功とも区別。異なる定義、枝、チェック対象の混同を避ける。
5. 未回収：既存研究ブランチ全件の正確な頭SHA・資料・CIの回収は未完。最新 Cauchy/Gale-dual/short-axis など一部の diagnostics 取得は404。ブランチ索引に残し、実ファイル確認後に加える。

## 5. 更新規約

全研究セッションの開始時にこの台帳、索引、上流の該当問題・最新祖先、既存PR、リポジトリの CONTRIBUTING/VERIFY 等を確認。終了時は追記方式で成果ID、対象ID、正確な仮定/結論、証明の位置、検証範囲、コミットSHA・blob・検証ログ・再現コマンド、公理、反例/失敗、残存課題を記録。条件付き証明、計算、未検証候補、上流受理を区別し、重複成果を加算しない。別ブランチ資料は可能な限り commit 固定リンクを使用。競合時は最新版再取得・統合、force push 禁止。公式提出は上流規約に従う独立ブランチに限定。担当/リースはこの台帳だけでは変更しない。公開できない成果は未反映と記録し、保全した原本と照合して追記。

### 追記テンプレート
- 日時 / 成果ID / 研究者:
- 問題ID / 元定義・仮定:
- 結論 / 区分:
- 証明・コード・commit/blob:
- 検証コマンド・環境・ログ・公理:
- 失敗/反例・適用限界:
- 残存課題 / 次の一手:


## 6. 2026-12-02 研究資料の回収と運用連携

自動研究タスク「Friedland予想の完全証明を継続」の既存指示に、毎回台帳/索引の最新版を読み、終了時に証明・検証・SHA・失敗・残存課題を追記する運用を追加した。従来3時間間隔と全予想の完了条件は維持。GitHubのブランチ検索 'friedland' の45件を4分冊のファイル目録に登録： [1](friedland-research/BRANCH_INVENTORY_20261202_PART1.md)、[2](friedland-research/BRANCH_INVENTORY_20261202_PART2.md)、[3](friedland-research/BRANCH_INVENTORY_20261202_PART3.md)、[4](friedland-research/BRANCH_INVENTORY_20261202_PART4.md)。41件の diagnostics 一覧を取得、4件は404（うち1件は公式還元用で Lean 本体は別途確認済）。Gale dual general / heterogeneous Cauchy / uniform short-axis はルート取得成功、diagnostics ディレクトリがルート一覧に存在しないことを確認。研究原本が別場所にある可能性は残る。目録はトップレベルのみで、全資料の再検証・原本コピーではない。以下は実文書を読み取った追加成果（新規Lean検証なし）。

### F-008 — 3-slice 偶数正方形 (M/C, Lean P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-three-even-squares-20261129/diagnostics/THREE_EVEN_SQUARE_FAMILY.md) blob 39ea63fd01996ade5aba1c4bfbc638c5202b9867。m=4+2t, t≥0 に対して grank_C(3,m,m)=6+3t。GF(3) 基底48×66、境界60×69、直接108×135の右逆と既存 grow/Cross の組合せという報告。新規有限証明のLean受理未確認。既知数学的ケースの形式化であり、新規一般予想解決ではない。

### F-009 — 4-slice 全正方形 (M/C, Lean P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-four-square-all-m-20261129/diagnostics/FOUR_SQUARE_ALL_M.md) blob 568236ddc5871aaffd525cd9874f4be781555c7d。m≥4, grank_C(4,m,m)=2m−1。4,5 の基底と幅2境界、直接6,7の検算、grow と Cross(4,2,4) を用いる。Cross の既存CI 46154267230、新規4条件はLean未受理。既知数学的ケースの形式化。

### F-010 — 5×5×c 全臨界幅 (M/C, Lean P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-five-five-all-rectangles-20261129/diagnostics/FIVE_FIVE_ALL_RECTANGLES.md) blob 75430d983368b5ea3edb236de60c6cb9e51c7b70。5≤c≤16、r=ceil(25c/(c+8))。c=5,6,7,8,10,12,14,16 の8アンカー、543750個のGF(3)右逆座標の検査報告、残り4幅は同ランクの投影で覆う。有限固定系列に限定。Lean未受理。再現コード certify_five_five_rectangles.py。

### F-011 — 7×9×c, 9≤c≤26 (M/C, Lean P)
[9..25](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-seven-nine-rectangular-strip-20261129/diagnostics/SEVEN_NINE_RECTANGULAR_STRIP.md) blob a3f8a98b346fe0373b424e8300ceee282c21876e、[26](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-seven-nine-twenty-six-gf3-20261129/diagnostics/SEVEN_NINE_TWENTY_SIX_GF3.md) blob 17ea7791f0dbd9b7f54d150e43026eb957f99202。r=ceil(63c/(c+14)); 17件GF(2)、c=26は41点・1638×1722 GF(3)。旧因子ゼロ埋め+2点では新63次元に最大59方向（c=10）で不足。c=24は旧第1/2因子固定を断念して再seed、c=26 GF(2)検索失敗は不可能性証明ではない。全18件のLean受理は未確認。固定帯であり c=27..48 や他a,b を証明しない。

### F-012 — 任意次元 modular→原命題橋渡し (P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-uniform-modp-to-rank-20261129/diagnostics/UNIFORM_TANGENT_CERTIFICATE_STATUS.md) blob 238f7058dc43d619a02ddb9f218c0af253910931。整数接行列の mod p 右逆または全射性から有限格子 witness、さらに臨界 r の IsGenericRank へ。既存 generic modular→complex CI 46156736987、新規4宣言のCI未確認。任意次元の witness の存在そのものは仮定であり、証明しない。

### F-013 — 完全証明の依存図と plateau (M/P)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-rectangular-rank-plateaus-20261129/diagnostics/FRIEDLAND_COMPLETE_PROOF_FLOW.md) blob 2084fdbcc448477aaf18e2df87ae86ded9a587a0。B=(a−1)(b−1), s=a+b−2, delta=B−c, k=floor((delta+1)s/(c+s)), r0=B+1−k。r0同値の幅では大きい幅の全射から小さい幅へ投影。k=0 は既存境界と投影から数学的に従うと報告、Lean候補は未受理。k−1→k の一般帰納は未解決。a=7,b=9 の40幅/23ランクブロック。全予想の原命題を変更しない。

### F-014 — q=2 二行Gale丸め (M/P, 依存未回収あり)
[記録](https://github.com/miracleyacchi-lab/open-math-agents/blob/55ac78f4c7d919100f3ffb66b96c2a7f1a8fb81f/diagnostics/FRIEDLAND_GALE_TWO_ROW_ROUNDING.md) blob 85705f6e66ab7a703c4c89d81cce1bc26db56a96。5≤a≤b≤c≤(a−1)(b−1), r=ceil(abc/(a+b+c−2)), d=ab−r, q=d−(a+b−2), h=r−c。q=2 (r=ab−a−b) の予想階数を数学的に主張。二行Galeと共有マークにより奇数dの丸め障害を除去する報告。先行q=2直和/Gale column-growth が未回収・未カーネル受理であり、独立に全証明を確認していない。GaleTwoRowRounding.lean は未コンパイル候補。この結果を公式証明扱いしない。

次の回収：全資料の一意blobごとの内容監査、過去CIとの結合、名前に friedland を含まない seven-85/TensorSevenNine/oma/Arxiv0805 系列、最新ブランチ原本の探索。台帳に列挙した14成果は互いに重複しうるため、件数は独立した証明数ではない。

## 7. 2026-12-02 手動研究：過去成果の再監査と固定長方形帯

**元Friedland予想は未解決。** 現在のPR #169348 は open/merged=false、提出head `8d17c3c15051e77a943e28d1aa026e2736fbb73d`。本セッションで取得したコミットstatusesは0、公式受理未確認。共通索引・旧45ブランチ目録と元private Spans/Border/Grid.LocalSpan/growを突合した。目録の取得は全証明の再検証ではない。今回のLeanカーネル実行なし。

### F-015 — 第一軸4の明示的二値基底全幅 (M/C、Lean P)

[数学的証明・検証コード](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-a4-explicit-linear-20261201/diagnostics/friedland-a4-binary-explicit-20261201)。基底5点の36×50接空間がGF(2)で階数36、6×5余因子の正確な恒等式 D(h)=h^5(h+1)^2 を再計算。P_l/Q_lの閉じた帰納式により、全m≥3でr=2m−1、係数上界max(1,m−3)を示す紙上結果。a≤4は原論文側で既知の範囲である。完全な一般Lean proofは未受理。

### F-016 — 固定 (7,9) 長方形臨界帯 (M/C、Lean P)

[証明書・検証コード](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-seven-nine-critical-strip-20261201/diagnostics/friedland-seven-nine-critical-strip-20261201)。c=9..25の17件GF(2)とc=26..47の22件GF(3)、計39内部幅にr=ceil(63c/(c+14))で全行階数の有限証明書。今回は両領域とも独立の算術実装で再計算し成功。c=48は既知境界定理。旧F-011を包含、二重加算しない。全幅を一体化するLean kernel proofと上流承認は未確認。

### F-017 — 第一軸8全正方形幅 (M/C、Lean P)

[原稿・25有限証明書・検証コード](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-eight-square-all-m-20261201/diagnostics/friedland-eight-square-all-m-20261201)。8≤m≤32の25形式GF(2) full rankを再検算（最下位ビット消去はm=28まで終了後計算時間で停止、m=29..32は別の最上位ピボット版で完全検証）。m=33の正確な原Grid.LocalSpan 72×74 GF(3)階数72、m=34の直接9248×9500 GF(2)階数9248、幅33→35の原Border 1088×1108 GF(11)、幅34→36の原Border 1120×1140 GF(11)、Cross(8,2,8)の32×32 GF(11)を再計算。原private growと組むことでm≥33の全幅へ繋ぐ数学的構成。厳密なLean統合は未受理。

### F-018 — 新規：固定 (8,8) 全臨界長方形帯 (M/C、Lean P)

[証明全文・係数・検証コード・ログ](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-eight-eight-critical-band-20261202/diagnostics/friedland-a8b8-critical-20261202)。8≤c≤49で grank_C(8,8,c)=ceil(64c/(c+14)) の数学的証明。内部41幅8..48をr(c)が一定の24極大区間に分割し、各区間最大幅の24有限接行列を23件GF(3)、幅42のみGF(5)で全行階数まで厳密確認。幅42は2688×2784、階数2688；探索時のC++右端行消去に加え別のC++左端列消去で再現。23件GF3は発見時MSB順とは異なるLSBピボット・行順で全件再検算。各区間の残りの幅は第3軸射影の全射性で証明し、c=49は元の臨界境界定理。係数0..4は bounded integer の許容域に収まる。**正方形だけの現在のH2とは異なる長方形の別ターゲット**なので、上流の元問題へ接続するLean proofを今後作る必要がある。新規GitHubブランチ最終研究commit `34bc92712a6f445f99f2b0accb5ca2abdbb40e1f`、リポジトリに文字通りの全係数JSON、標準Python+ C++17 verifier とログを保存。正準JSON SHA-256 `18b3c3a16b65799b1b6bb3e23a68d8a8e3c396f0cc7ae2ce3943566d9c51a5b8`。再現: cd diagnostics/friedland-a8b8-critical-20261202 && python3 verify_24_anchors.py。成功表示: ALL_24_ANCHORS_EXACTLY_VERIFIED。Actionsの取得結果は0 runsでCI成功の根拠にならない。Lean未受理、原予想未解決。

**継続課題**：7-slice H1の12個の有限仮定→原Lean定義の完全接続、8-slice全幅の正式カーネル証明、a≥9および任意a≤b≤cの帰納的な非欠損証明、長方形帯の上流の正確な対象への接続。単なる有限探索の延長では無限のFriedland予想は閉じない。すべての成果でM/CとK/L/Uを区別する。

## 8. 2026-12-02 手動研究：任意の第一・第二軸に通用する明示的証明と全次元障害

**元予想は引き続き未解決。** 既存F-013の境界プラトーおよび既存Gale q=2資料と重複を除いて整理する。今回の新一般構成・数学的証明・計算コードは [研究ブランチ](https://github.com/miracleyacchi-lab/open-math-agents/tree/research/friedland-uniform-explicit-20261202/diagnostics/friedland-uniform-explicit-20261202) の `THEOREMS.md` （blob `2d501c6079bf60c97eeac0be340ffb724a2b51fb`）、最終研究コミット `31962e8499a2a9cf0ac04c1d264d64db651914e7`。原private定義は未変更。

### F-019 — 任意 a,b の明示的整数接空間証人 (M / C, Lean P)

**主張：** a,b≥2、B=(a−1)(b−1)、1≤c≤B+1 に対し、r=B+1 点の接空間が **Q^(a*b*c)** 全体を張る。x0=e0,y0=f0,z0=0（c=B+1では z0=g_B）、1≤i≤a−1、1≤j≤b−1 に対し xij=e_i+j e0、yij=f_j+i f0、zij=g_((i−1)(b−1)+j−1)（座標が存在するとき。残り0）。係数非負整数 ≤max(a−1,b−1)。商空間 Mat(a,b)/span{x_t y_t} の基底 E_i,F_j に対し微分が (s−l)E_l−tF_t、−sE_s+(t−j)F_j を生成するため、**全 a,b にわたり計算探索なしで証明**。各スライスの独立変分を合成。c≤B で最後の `L=ceil(B/(a+b−1))` 幅、すなわち b≤c≤B と B−L+1≤c に対して `r0=B+1` となり、原命題の bounded witness を直接与える。**ランク帯自体は以前のF-013でも知られた範囲**であり、今回の新たな成果は小座標の実際の証人と一様な線形代数証明。有限検算: GF101/GF103 の実接行列、および66個の局所商行列の全階数、成功。復元: `python3 diagnostics/friedland-uniform-explicit-20261202/verify_explicit_boundary.py`。Lean形式化未実施、受理公理の新規監査なし。

### F-020 — 全 a,b,c の線形整数格子への変換強化 (M、Lean P)

**条件付き命題:** a,b,c,r≥1、複素数体上のr項接空間全域性を仮定すれば、整数因子を 0≤x≤b+c−1、0≤y≤a+c−1、0≤z≤a+b−1 と選び直して同じ全域性を得る。非零最大小行列式の変数次数を、各点の Euler 関係 `Σ x X=Σ y Y=Σ z Z` により三方向で1ずつ改善した。非零多項式の格子上非零評価で結論。従前の `THEOREM_GENERAL.md` の上界より各方向で1改善。**非欠損性そのものを仮定から導く結果ではない。**

### F-021 — 全 n≥4 におけるゼロ埋め一軸拡張の不可能性 (M / C)

古いr点の第三因子を新座標で全て0にし、k点だけを追加する方式の新スライス接行列階数は、任意 a,b,c に対し **≤r+k(a+b−1)**。一般の線形代数による厳密な必要条件。特に n≥4、r=ceil(n³/(3n−2))、k=ceil(n²(n+1)/(3n−1))−r とすると r+k(2n−1)<n²。n=4,…,9は整数表、n≥10は正の多項式 `n²(n−10)+9n−2` による有理不等式で全 n を証明。**予想の反例ではなく、この具体的な方法への無限次元障害**。有限の回帰検算 n=4..10000 と符号の証明は `THEOREMS.md` および `verify_universal_arithmetic.py`。

### F-022 — q=2 境界の1パラメータ系列と新しい有限証明書 (C / M-conditional / Lean P)

a=n、b=n+2、c=n²−n−1、r=n²−2、n≥4 のとき r(a+b+c−2)−abc=2、`r0=r`、q=(ab−r)−(a+b−2)=2。既存のVandermonde局所回路上界 `c≤r−ceil(r/a)` を**ちょうど幅1だけ越える**。従来の [Gale q=2丸め原稿](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-gale-two-row-rounding-20261201/diagnostics/FRIEDLAND_GALE_TWO_ROW_ROUNDING.md) は a≥5 についてこの種の形式の一般成立を主張するが、先行q-plane direct-sumとGale接続の独立カーネル検証が未完。従って全 n の「新規独立証明」扱いはしない。

**今回新しく確定した有限例:** n=4、(a,b,c)=(4,6,11)、r=14。14個のGF3係数の実接行列 **264×294、rank264**。探索実装とは別のNumPy稠密Gauss–Jordanで**右逆行列の 264²=69,696 成分 A*B=I** を検証。さらに別のJavaScriptビット並列GF3消去でも階数264一致。係数は `finite_4_6_11_gf3.json`（blob `3136408c22645f8b30b0a3a54bce4636274f327b`）、コード `verify_4_6_11_right_inverse.py`（blob `bacc88970a749ea8913cec8f2895db6dcefb5790`）。ローカル原データSHA256 `9d276f5b97434d5ae7966dcf7febc33a60cd2579b847535f9c01b83f21303bda`（GitHub上の整形済みJSONとは別バイト列）。この有限形式の複素接空間全域性は厳密なmod3非零小行列式から従うが、無限 n は従わない。

**総括・次の課題:** 今回の完全な数学的証明は「任意の a,b に対する境界付近の明示的因子」と「一般の整数証人格子」「一軸ゼロ埋め障害」。原予想のさらに内側では r=B+1 から B または B−1 へ**項数を減らす一様機構**が必要。先行Gale q-plane direct-sumの原定義・前提・接続の証明を独立に監査し、今回の明示的基底式のLean形式化と、q=2（さらにはq≥3）の幾何学的帰納を優先する。元予想の証明完了、上流PR受理、Leanカーネル受理のいずれも新たには主張しない。


## 9. 2026-12-02 手動研究：正方形上位3ランク帯と二パラメータ長方形（F-023, F-024）

本節は[独立監査チェックポイント](friedland-research/F023_F024_CHECKPOINT_20261202.md)（commit `6f943d9b12b60d43f402f9e3243d3ca2c76f986b`）の要約。**元予想は未解決、Lean公式チェッカー未受理。** 過去のF-013/F-014および uniform (k+1)-marked k-planeとの重複を明示しており、独立解決件数には加えない。

### F-023：正方形2軸の上位3ランク帯（M/C, Lean P）

全 `n≥3`, `a=b=n+1` について `B=n²`、`r0(c)=ceil((n+1)² c/(2n+c))`。予想ランク `B+1` は `B-ceil(B/(2n+1))+1≤c≤B`（既知境界）、`B` は `n(n-1)+1≤c≤B-ceil(B/(2n+1))`、`B-1` は `n(n-1)-floor((n-1)/2)≤c≤n(n-1)`。偶数/奇数nの森・巡回閉路摂動、m=n+1標識点の一階摂動、局所開条件の同時特殊化を数学的に展開した。証明と検算の詳細はチェックポイント参照。n=3,5の元full Jacobian GF101階数112/112,792/792、偶数n=4,6,8,10でGF101とGF103いずれもfull、n=3..15標識局所GF101で13/13 full、n=3..8元全テンソルGF101で6/6 full（n4最初の配置299/300→変更して300/300）。一般Lean核検証は未実施。先行F-013・deficit-one・deficit-two原稿の結論と重なる。

### F-024：一般長方形の二パラメータ完全次元系列（M/C, Lean P）

全 `n≥3,t≥1` に対し `(a,b,c)=(n+1,1+nt,n(n-1)t)`、`r=(n²-1)t` で元三因子接空間全域性を導く数学的証明を、標識対角点、差1/2の内部摂動、外部arm係数 `p_(i,ell)` の一階摂動および共通第一/第二因子の同時特殊化により独立に展開した。t≥2で厳密長方形。n=3..9,t=1..4の局所元ヤコビ行列GF101全28形式最大階数、最大3330×17920 rank3330。予想ランクrが同じ射影先の幅にも適用できる。**旧 `FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md` の既存無限族と一致するため、新規の独立全予想解決ではない。** Lean形式化・上流元ターゲットへの統合は未実施。

再現用全17ファイル ZIP SHA256 `0a122348b57aa8829dfdc265250e2257cffb83baf7a3d237670bda0a39111921`、個別証明書・GF101/GF103 exact mod-rank・算術ログを保存。新たな一般理論の未解決点は a≠b の任意形式、q≥3 deficit、元 H1/H2 の正式Lean接続。


## 10. 2026-12-02 手動研究：1余りの厳密長方形と複数余り共有点（F-025, F-026）

**元予想は未解決。公式Leanカーネル受理なし。** F-023/F-024後に、標識点局所構成の適用限界と、その限界を越える候補を独立に再検証した。詳細は [F-025](friedland-research/F025_SHIFTED_RECTANGULAR_20261202.md) と [F-026](friedland-research/F026_SHARED_MARKS_MULTI_RESIDUE_20261202.md)、会話添付の研究パッケージ `FRIEDLAND_GENERALIZATION_20261202_V2.zip`。全33ファイルのSHA256・ZIP検査済み、アーカイブ SHA256 `39b2d9431b3a1c7c9eeb9cb1083e51fac320da6b8e22dd87a5572db881f53f1e`。

### F-025 — 第二軸に1余りの一般長方形（M/C、Lean P、先行研究と重複）

全 `n≥3,t≥1` で `(a,b,c)=(n+1,nt+2,n((n-1)t+1))`、`r=(n+1)((n-1)t+1)`。算術 `r(a+b+c-2)-abc=r` かつ `0<r<a+b+c-2` から期待階数 `ceil(abc/(a+b+c-2))=r`。内側 `m=n+1` 対角標識点、`m(m-3)` gap-1/2 内部摂動点、`(t-1)m(n-1)` full-arm点、残った第2軸1列の`n`点 `(e_i+θe_0,f_L,0)` と1 dummy点の局所構成。残余1列の双対方程式 `H_iL+θH_0L=0` と `H_iL(z_i)=0` により `H_0L(z_1)=…=H_0L(z_n)=0`（θ≠0）、線形独立性で消える。内側/full-armは先行の厳密一次摂動・同時多項式特殊化を用い、hブロックを組み上げる。GF101で局所28/28、元の全三軸Jacobian6/6（最大 `(6,12,45)` の rank3240）を独立検算。**これは既存 `FRIEDLAND_UNIFORM_K_PLUS_ONE_MARKS.md` の一般定理の特別な場合であり、独立新規定理・元予想の完全解決とは数えない。**

### F-026 — 一般的な局所次元障害（M）と共有点による候補（C/未証明）

全 `n≥3,t≥1,2≤s≤n-1` に対して `a=n+1,b=nt+s+1,h=(n-1)t+s-1,c=nh,q=n-s,r=(n+1)h+q` と置くと `r=ceil(abc/(a+b+c-2))`。元の各局所ブロックが `m=n+1` 個の非零第三因子付き点のみを持ち、残るr−m点の第三因子を0とする制約下では、接空間次元が `n*r+m*(a+b-2)` 以下なので、必要な `ab*n` に **`q=n-s` 次元不足することを厳密証明**。別々に1点ずつ全hブロックへ追加するにも q<h で足りない。全22,230整数組の境界・式を別実装チェック（数値チェックは代数証明の補助）。

従来の `m*h` grouped marked点に加え `q` 個の非零第三因子を **全hブロックで共有** すると、実際の三因子接ヤコビ行列は n=3..5,t=1..2,2≤s<n の **全12形式でGF101上の完全全行階数**、共有なしは各形式 `h*q` 次元不足。GF103でも7形式一致、5×7×16ではNumPy独立Gauss–Jordan確認。固定x/yで共有点の第三因子を0にした接行列 `A0` と共有点の新x/y変分列 `C(ζ)` に対し、左零空間基底Lを使う **厳密な同値** `rank([A0 C])=rank(A0)+rank(L C)` を確認。小剰余行列は代表例 `(5,7,16)` で8×24 rank8、`(6,8,25)` で15×42 rank15。**全n,t,sでrank(A0)=abc-hq とrank(L C)=hqを証明することが未解決の中心問題**。有限体実験から無限証明を主張しない。元予想への結論なし。

次に進める厳密課題：A0と共有点の余核を一般のGale双対／Cauchy型行列として明示し、全n,t,sに対する非零最大小行列式を構成する。元PR #169348と自動研究タスクのスケジュールは変更しない。


## 11. 2026-12-02 手動研究：F-027 Hall–Rado 還元と F-028 完全明示係数候補

**Friedland元予想は未解決。新規Leanカーネル受理なし。** F-025/F-026の追加監査を[F-027証明](friedland-research/F027_ONE_SHARED_MARK_RADO_20261202.md)（commit `3b1c1fe6ae3413c25d50e3fa89096608ba727809`）と[F-028明示公式](friedland-research/F028_EXPLICIT_SHARED_MARK_CANDIDATE_20261202.md)（commit `543918c2413293ac263f4cc9dc1278dc458284f6`）へ公開。

**F-027（抽象数学定理M、適用は一般未証明O、有限GF101/103 C）：** s=n−1, q=n−s=1の共有点1個のとき、固定第一/第二因子と一各局所余核が1次元という仮定下、共有第三因子を選んで接空間全射を得ることと、全ブロック部分集合 J に対する `dim(Σ_(g∈J) S_g)≥|J|` が**必要十分**である。線形Hall–Radoの帰納法を独立に証明。元の有限実験を拡張し、GF101で n,t の**9組・5183非空部分集合**、GF103で**4組・420非空部分集合**すべて最大階数 `min(n|J|,a+b-2)` を確認。**任意n,tでの局所余核1次元・一般位置公式は未証明。**

**F-028（明示全次元候補P、有限証明書C、全次元存在はO）：** 任意 n≥3,t≥1,2≤s≤n−1 と r=(n+1)((n−1)t+s−1)+(n−s) に対し、全r項の係数を乱数なしで完全指定。各uの第2因子は `y_u(j)=(u+1)^j`、grouped標識点 u=G(n+1)+i の第1因子は `x_u=e_i+(u+1)e_(i+1)+(u+1)^2e_(i+2)`（巡回）、第3因子はGブロックの標準基底/全和、残り q=n−s の共有点は `x_u(i)=i+1`、`z_u(k)=(k+1)^(u-(n+1)h+1)`。**元の3軸接ヤコビGF101で19形式、GF103で5形式、GF1009で2形式で全行階数**。代表(5,7,16), r22 は560×616行列の**616×560右逆を計算し、313600個のAB=I成分を全検算**。この明示係数の全n,t,s非退化性は未証明。単一モーメント曲線など他の単純特殊化は一部有限例で階数不足となり、全般への飛躍は禁物。

**F-026追加：** 共有点によるGF101元全テンソル階数検証は旧12件に大きい5件を追加し17件全成功。s≥2の独立標識点配置は各ブロック n−s 次元不足という一般障害は証明済み。Gale欠損 `ab-r-(a+b-2)=t+2` はtとともに無界であり、固定欠損の定理だけでは全系列を閉じられない。

再現用ログは同セッションの会話アーティファクトに保存。**最重要未解決:** F-028明示係数の元接行列に全n,t,sで非零な最大小行列式があること、またはF-027 Hall条件と各局所余核一次元性を全次元で証明すること。原PR #169348／既存自動タスクの設定は変更しない。


### F-029（索引に先行記録済み、台帳の照合追記）
[F029原稿](friedland-research/F029_AUGMENTED_PENCIL_20261202.md) commit 56a5c11f1ad093d4f588018b506810234630e59e、blob 7ac9794e749278291faf7118c941216bd220a143 を今回再取得。任意 n>=2,a,b>=n+1,R>=n+1 の標識点 n+1 局所最大階数、混合幅分割、F026の基準余核次元の紙上証明。F029時点の検証・失敗・限定範囲は原稿参照。Lean新規受理なし。F031と重複する結果は独立に数えない。


## 12. 2026-12-02 自動研究：F-031 — 任意標識点数の有限種還元

**元予想未解決、公式Leanカーネル新規受理なし。** 対象 Arxiv.0805.3777.isGenericRank_of_le_critical、特に R3.H3。上流 main a27429dc549748dad6ffe07bd94f658b54f17757、fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f、両規約 blob 228cc50c53b5296ba6ca69d9d7fd5c90efa884f2、原R3 blob 76e3cefaec3b6b47421241f4b27a01e9a56e0ac8 を確認。PR169348、110046、130198、109703、fork16 は open、36794 は merged。条件付き7-slice CI46203442290 success（既存12仮定を消去したことにはならない）。F029の局所余り1の原稿を再取得済み。公式提出ブランチは変更なし。

- **M-cond（一般n）／M/C（n=2..8）:** n>=2、m>=n、a,b>=m、R>=m。標識第三因子は非空Zariski開集合から選ぶ（Vandermondeに制限しても一般位置で成立するが、相異なるパラメータなら常に成立するとは主張しない）。その他の第三因子0。最大実接空間階数 min(nab,nR+m(a+b-2))。m=Kn+j を n群と n+j 群に分け、局所 core C(n,M) と disjoint cross X(n,M)（M=n..2n-1）を条件とする。外部armの各残余を n-j 次元座標部分空間とし、循環配置で出現回数 q/q+1 に平衡化。中心剰余 w<n と結合し、Vandermonde係数による実rank-one dummyで全消去、最後以外の各n方程式の独立も証明。従って固定nの2n有限種から**任意 m,a,b,R** の局所定理へ帰納なしで到達。n自体は未解決。先行 Kn/Kn+1 と重複を除き、任意jと両外部幅・中心剰余同時処理が新しい到達点。
- **厳密有限C:** n=2..8 の全70種（うちn=2の4種は0次元）をGF1009でrankと必要なrow-prefix rankまで検算、全attempt=1。最大 C(8,15) 1264×1260 rank1260 prefix1256、matrix SHA256 1b3cc29b012a46d2863100c9fd65db8de264ca9b2cb738cf46935eacbb946927。決定的SHA256 counterで実係数復元。有限証明と一般紙上還元の組合せで n<=8 の任意標識数・外部幅を証明。n=3は別途Lタイルで全種の紙上証明も記録。
- **元形式への十分条件:** s=a+b-2,r=ceil(abc/(s+c)),d=ab-r。cを n_i∈[2,8] に分割し m_i=max(n_i,ceil(n_i*d/s))<=a、sum m_i<=r なら局所全射を互いに素な標識集合で結合し複素一般階数r。奇数 n∈{3,5,7}、奇数a>=n+2,b>=a、n|(a+b-2)、c=(n-1)b-a+2,r=ac/n は完全次元H3端点（全軸奇数で三pencil不適用）。他の研究との重複はあり得る。n=3の独立検算はGF1009局所108、GF101局所54、元形式7（全Jacobian4、直和ブロック3）。4<=a<=b<=40の端点の幅2/3算術スクリーン 112967中5072、うち2084でm3≡2 mod3。独立解決件数ではない。
- **証拠:** [F031証明](friedland-research/F031_MARKED_SEED_REDUCTION_20261202.md)、[seed verifier](friedland-research/verify_friedland_mark_seed_reduction.py)、[ログ抜粋](friedland-research/F031_SEED_VERIFICATION_LOG.txt)、[Lean算術候補](friedland-research/MarkedSeedReductionArithmetic.lean)。4ファイル commit 4a77f7398c6e19d3e3ab7fa36853ca9a517b996a、proof blob 26772ef4a02378efe8cfcc15d9b532c807bf16fb、verifier f9048203ea575342a931619f6f1d9effa4b351cc、log 08a6510ca212d1ffbc3fcd93343b2137eaf8e534、Lean f35cd58b15aace067c3b47c153089306910ef3ac。全4ファイルを同commitから読み戻し確認。再現 cd diagnostics/friedland-research && python verify_friedland_mark_seed_reduction.py --max-n 8。全ログSHA256 c915fd4f8fc700a447457a536e7ab503396eb9f72f7d213e69764ae1b0e51dd9、ローカル完全原稿 b82038d8abbb1e87faec149bf7e667fa6f513d0f6236b4449106d1d3f55596ba。初回の遅いNumPy版の全体検算は時間切れ、整数Numba版へ変更し7件完了。新規Actions head_sha照会0 runs。Lean/lakeなし、候補は算術のみ、#print axioms 未実行。**新規Lean受理なし。**
- **残存義務:** n>=9 の全C/X種を一様構成、分割予算不足・大欠損・共有点の一般構成、7-sliceの正確な12条件、全Lean橋渡しと元予想全依存のカーネル検証。上記をもって研究を完了としない。


## 13. 2026-12-02 手動研究 F-032：全次元 C(n,n) と X(n,n) の完全な数学的補題・交差幅障害・n=9,10 seeds

**原Friedland予想は未解決。新規Leanカーネル受理・公式PR受理なし。** [F-032の証明全文](https://github.com/miracleyacchi-lab/open-math-agents/blob/756985343e9f9693caa79e6ac2ce775a99784bdb/diagnostics/friedland-f032-universal-core-cross-20261202/THEOREMS.md)（研究commit `756985343e9f9693caa79e6ac2ce775a99784bdb`、blob `6798ae165ba0d8dd7637e53dffed08a6734c45c6`）と検証ZIP `FRIEDLAND_F032_PROOF_AUDIT_20261202.zip` （27原本、ZIP SHA256 `2d8148ec4e046587a373cc51a65200ae89a6a8656835bfafd520fd95b76f5524`）を照合・保存。

- **M-unconditional：全 n≥3 の標識中核 C(n,n)**。n個の点 `(e_i,e_i,z_i)`（`z_i`基底）と `R=(n−1)(n−2)`個の0-third dummy `x_l(i)=l^i, y_l(j)=l^(n j)` で実際のn×n×n接空間が全域を張る。双対各第三方向で高々R項の疎多項式がR個の相異なる正の点で零となるため一般化Vandermonde独立性より零、という一般nの証明。完全な元接ヤコビGF1009も n=3..10の8形式で全行階数を独立検算。
- **M-unconditional：全 n≥3 の交差基底 X(n,n)**。n行側third `z_i=e_i`、n列側 `w_j=e_j+ε e_(j+1 mod n)`、`R=n(n−2)`個の上と同じ0-third dummy。ε=0の双対核はn次元で、各第三方向に1次元の疎一般化Vandermonde零空間を持ち、その全係数が非零。仮にdetがεの恒等零多項式なら、C(ε)上のkernelを多項式化・ε=0最初項へ特殊化する。対角のmark条件が `H_(j,j,j+1)=0` を強制し、各基底の非零係数に矛盾。よってdetは非零、次数≤n²なので ε=1,…,n²+1 のいずれかに整数係数証人がある。zの一般位置条件も非空Zariski開集合の交差から同時達成。GF1009の元n³×n³接行列 n3..13でε=0がn次元不足、ε=1,2 full；縮約n²×n² n3..31で同じ結果。**これでF031のC(n,n),X(n,n)の両基底は全nで紙上証明された。**
- **M-unconditional：交差幅dが小さすぎると不可**。n行×d列をd(n−2)個の0-third dummyで処理すると、任意のmark/dummy因子で双対余核 `≥ max(0,d(n−2d))`。証明：dummy rank-one行列のspan直交補Uはdim h≥2d、n個の第三slice各U、行markに高々nd、列markに高々dh制約 ⇒残り≥(n−d)h−nd。よってn>2dでは**最適項数の交差ブロック分割が不可能**。GF1009 d=2,3,4の各nで下限と実欠損一致。
- **M-unconditional：元交差ヤコビの厳密な商縮約**。dummy `x_l(i)=λ_l^i,y_l(j)=λ_l^(n j)` のspan直交補Uを `P(Z)G(Z), deg G<2d`（P=∏(Z−λ_l)）に同一視。行markの `U_i=ker(row_i:U→K^d)` と列markの係数c_jiから `Φ:⊕U_i→⊕K^n` を作り、元接空間全射⇔Φ単射を厳密証明。行射影が全射ならΦはnd×nd、元の nd(n−2) 次から大きく圧縮。原crossとΦはn=5,7,9の複数例で完全一致し、n3..31のd=ceil(n/2)におけるΦはGF1009 full。全n,dの一般非退化性は未証明（n=dは上述の全n証明あり）。
- **C-new：F031の n=9,10 全38有限seed**。n9のC/X各9（M=9..17）、n10のC/X各10（M=10..19）をGF1009完全階数・Cのprefix独立性まで再現。最大C(9,17):1904/1904(prefix1899)、C(10,19):2736/2736(prefix2730)、X(9,17):1071/1071、X(10,19):1520/1520。C(n,M)のdeterministic平坦Vandermonde因子を含み、Xには元行列とΦの独立監査。元mark局所 n9 a11 b18 R165 rank1782/1782、n10 a12 b20 R204 rank2400/2400。**F031の紙上の全marked数/外部幅への還元を仮定した場合**、n≤10の全seed前提が成立し、例えば `(11,18+9t,135+72t)` の `r=165+88t`、`(12,20+10t,170+90t)` の `r=204+108t` (t≥0) という無限の厳密長方形系列へ適用可能。ただし先行F031のLean形式化・元定義への全接続は未受理。

**残存:** C(n,n+j),X(n,n+j)（1≤j<n）の一般n証明、交差Φの一般非退化性、F031全証明の元Leanカーネル受理、Friedland元予想の他の分岐。上流PR #169348と定期タスク設定は変更していない。


### F-032 追記：全nの X(n,n) を非数値の摂動証明で閉じ、C(n,n+j) の双対余核を縮約

[更新済み定理A–E原稿](https://github.com/miracleyacchi-lab/open-math-agents/blob/f0efcb3d5883d6f35d7a8332379afd73111ea588/diagnostics/friedland-f032-universal-core-cross-20261202/THEOREMS.md)（commit `f0efcb3d5883d6f35d7a8332379afd73111ea588`, blob `e60ea475cec56d8bafc951baae14606c447a5b56`）。**D：全n≥3のX(n,n)は無条件の紙上数学証明**。第三因子を行mark `z_i=e_i`、列mark `w_j=e_j+εe_(j+1 mod n)` とするとε=0の双対核はn次元、疎Vandermondeの各許容座標が非零。εを有理関数とみてdet恒等零を仮定すると先頭係数H0はこの核に属するが、対角のrow/column markから各 `H_(j,j,j+1)=0` が強制されてn個の核係数が全滅し矛盾。det次数≤n²、したがって `1≤ε≤n²+1` の正整数から有効な証人が選べる。元接ヤコビのGF1009 n=3..13ではε=0 corank n、ε=1,2 full、縮約n²行列n=3..31でも再現。元F031に必要な一般位置は非零多項式の開集合の交差で処理可能で、任意nのX(n,n)が数学的に成立するがLean未受理。

**E：全n≥3,j≥0,M=n+j** でFlat Vandermonde dummy `R=ceil((n−2)M(M−1)/n)`を用いたC(n,M)の双対余核次元は `≤n*floor(2j(n+j−1)/n)`。証明は各mark評価pで許容単項式数 `(M−1)(M−2)`、R個の正実根に対する一般化Vandermonde階数とn個のmark第三因子の一次独立性。特にC(n,n+1)は余核≤2nだが全射は未証明。整数恒等式n3..99全jを検算。**元Friedland予想未解決、公式Lean新規受理なし。**


## 14. 2026-12-02 手動研究 F-033 — C(n,n+1) の厳密 2n×2n 縮約、generic-mark 不変性、有限直接証明書

**元Friedland予想は未解決。新規Leanカーネル受理なし。** [F-033独立数学原稿](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-c-n-nplus1-residual-20261202/diagnostics/friedland-f033-c-nplus1/THEOREM.md)、[実行コード](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-c-n-nplus1-residual-20261202/diagnostics/friedland-f033-c-nplus1/verify_residual.py)。会話アーティファクト `FRIEDLAND_F033_PROOF_AUDIT_20261202.zip`（16ファイル・SHA256 `21dfd5fa9733a7f82c35d6093774ab32517a335ddeec3b06341674200b02b2b2`、ZIP CRC / SHA256SUMS 全照合成功）。

**F033.1 (M、全n≥3)**：n次元第三軸、m=n+1標識、R=(n−2)(n+1) dummy（第三因子0）に対し、標識第三因子 `z_i=e_i (i<n),z_n=sum_i gamma_i e_i`、dummy `x_l(i)=l^i,y_l(j)=l^((n+1)j),1≤l≤R` を取る。各独立標識p<n方向で許容指数集合 `E_p={i+(n+1)j | i≠j, i≠p,j≠p}` は `R+2` 個、正実根l=1..Rの一般化Vandermonde評価は行階数R。したがって各方向の余核は厳密に2次元。それらを合成した **2n×2n行列K_n(gamma)** を明示すると、**元の実接空間双対の核次元 = 2n−rank(K_n(gamma))**。接空間全域性⇔`det K_n(gamma)≠0`。この同値は全nについて代数的に証明（Lean未形式化）。ここでC(n,n+1)の元prefix条件はD_C=nRなので全階数と同値。

**F033.2 (M、全n≥3)**：`K_n(gamma)=K_n(1)*diag(gamma_0 I_2,...,gamma_(n−1) I_2)`、従って `det K_n(gamma)=(prod gamma_i²)*det K_n(1)`。一般位置（gamma_i≠0）では成否は第三因子係数に依存しない。**det K_n(1)≠0を全nについて証明することはまだ未解決。**

**C（厳密有限体証明書）**：GF1009とGF1013の両方でn=3..17、合計**30/30**個の2n×2n縮約行列全階数、GF1009 n3..8で元の3因子接空間行列直接6/6全階数（n8で648×1638 rank648）。n3,4,5,6にはGF1009で元行列の明示的な右逆を再構成しAB=Iの**合計131,140成分**をすべて整数剰余演算で検算。gamma行列式の積恒等式n3..17の15/15検算。n3..17は各個の厳密有限証明であるが全nの証明ではない。

**検討して棄却した証明方針**：lambda_l=q^lの最高次数項の一意対応による非零detの証明は、n3..20で最大重み対応が非一意、最上位符号行列が特異。lambdaの指数l²/l³・ランダム単調増加でも小nの一意最大対応なし。これはその簡単な**証明方法の失敗**であり本当のdetやFriedlandの反例ではない。

**次の厳密な仕事**：det K_n(1)の全n非零性をCauchy/Schur/Hermite補間や多段漸近展開で証明する、あるいは明示係数の一般n反例を見つけて修正する。その後もC(n,n+j),X(n,n+j) (j≥2) と他のFriedland依存命題・元Lean形式化が残る。元PR #169348は変更せず。


## 15. 2026-12-02 手動 F-034 — 全次元の標識中核・交差条件を整数フローで解消

**M（一般数学証明、有限小例16件の明示組合せ証明書込み）＋C（追加の有限検算）、Lean未受理、元Friedland予想は未解決。** [F-034証明全文](friedland-research/F034_ALL_DIMENSION_MARKED_SEEDS_20261202.md)、commit `11609763c5cf60a60f6e4e575d28fabc83f2c411`、blob `728fe258efca2011c79e4517e3f819d2f6c985c6` 読み戻し確認。

- 全n≥3、n≤M<2nの C(n,M) および全n≥3、M≥nの X(n,M) を、欠けたセルごとに独立なn−2標識方向を割り当て、第一・第二因子の摂動の一次係数で消去する構成により証明。Xの全次元は均衡巡回多重グラフのカット不等式と整数フロー、Cは次数を均衡させた二部巡回グラフと各(欠けセル,標識)容量1付き整数フローを使用。CのR=floor(D/n) 行独立とR=ceil(D/n) 全射をそれぞれ証明し、共通の非空Zariski開集合でprefix条件を同時達成。n=2の残余は0。
- CのM<8の全有限例（上下16件）について明示割当を独立標準ライブラリ検証。205件の整数フロー割当(n=3..12)と46件の実際の摂動評価行列(GF1009、n=3..6)は全成功。これは一般証明を補助する検算であり外挿ではない。eps=1固定が失敗する例あり、一般証明は適切なepsの存在。F033の特定det K_n全n非零性はなお未証明だが、Cの存在証明には不要となった。
- F031の紙上還元により全n≥2,m≥n,a,b≥m,R≥mで標識局所最大階数 min(nab,nR+m(a+b−2))。これによりF031の固定n seed仮定は全次元で解消（Lean接続未実施）。原予想ではr=ceil(abc/(a+b+c−2)), d=ab−r,s=a+b−2とし、c=sum n_i、n_i≥2、m_i=max(n_i,ceil(n_i*d/s))≤a、sum m_i≤rを満たす分割があるとき成立。任意n≥3,a≥n+1,b≥a,n|(a+b−2)なら c=(n−1)b−a+2, r=ac/n の完全次元系列を証明。既知結果との重複可能性あり。
- **残余**：互いに素な分割条件そのものは万能でない。(7,8,9),r=23では幅9/7分割は最大幅2で奇数、幅8分割は4×6=24>23。原予想の反例ではない。共有標識点・重なりを許した接空間の結合で全体の予算不足を解消する一般定理が必要。Lean全接続、元予想の他分岐未完。公式PR #169348および定期タスクは変更なし。

ローカルの完全証明・検証コード・16小例JSON・実行ログ・SHA256一覧を含むアーカイブ `FRIEDLAND_F034_PROOF_AUDIT.zip` SHA256 `8d7eb214f0464da14808f212430808d9f6ad9e6dfe38d81839ca43d02dbadba6`、CRCと全記載ファイルのSHA256を照合済み。


## 16. 2026-12-02 手動方針転換 — 局所条件だけでは無限族を覆えない

ユーザーの指摘に対応し、F-034の互いに素な標識分割の十分条件が、既知の単独例だけでなく無限族で失敗することを紙上で証明。**局所条件の追加・有限seed範囲拡大を完全証明の進展として数えない。**

N=6k (k≥1), a=b=c=N, r=ceil(N³/(3N−2)), d=N²−r, s=2N−2 とする。N²/3+N/2−N³/(3N−2)=N(5N−6)/(6(3N−2))>1 より r<N²/3+N/2、従って d>2N²/3−N/2。よって 3d>Ns、2d>(2N/3)s。F034のブロック幅 ℓ≥2 と標識数 m≤N が満たす ℓd≤ms から ℓ=2、m≥2N/3+1 が必要。N/2ブロックの合計標識数≥N²/3+N/2>r。任意kで不可能、軸の置換でも同じ。幅1を許す場合も、その接空間階数≤r+m(2N−m−1) (m≤N) より d≤m(2N−m−1)。m≤N/3なら m(2N−m−1)≤5N²/9−N/3<d なので幅1には m≥N/3+1 が必要。幅1/2混合でも総標識数≥N²/3+N/2>r。ここで幅≥3でm>Nを用いる別の構成は排除していない。**既知の立方体形式そのものの反例ではなく、この制約付き証明方式の障害。** Lean検証なし。

優先課題：全体の正確な接空間全射を期待ランクr項で直接構成する、または共有標識点の一般的結合定理を証明し、その適用条件が全未解決形式を覆うことまで示す。各点の行列接空間の商像U_t⊂Q=(C^a⊗C^b)/span{x_t⊗y_t} を用いるなら、任意の許容形式に対して Σ_t U_t⊗span(z_t)=Q⊗C^c を証明する必要がある。単なる条件付き還元、追加局所補題、個別有限例を原予想の解決としない。元予想は未解決。


### F-035-local | 2026-12-02 JST | Overmarked three-slice tangents (M/C; Lean P)

- Target: `Arxiv.0805.3777.isGenericRank_of_le_critical`, R3.H3 and proposed R3.H3.R1 (#168847). Paper theorem: A>=3, k,E>=0, a=A+k, m=A+2k, b=m+E, R>=m. For a*b*3 with m marked nonzero third factors and R-m zero third factors, maximum derivative rank = min(3ab,3R+m(a+b-2)). In particular a<=m<=2a-3, m<=b. Unlike F031/F034, permits m>a. Proof uses double-mark first-order perturbation, 9 finite core tilings, external triple elimination, balanced-support Vandermonde completion and nonzero minors. No assumed unbounded seed condition.
- Global consequence (paper): ordered critical a>=4, r=ceil(abc/(a+b+c-2)), d=ab-r, s=a+b-2. If 3|c, m=max(3,ceil(3d/s)), cm<=3r, m<=b, m<=2a-3, then generic rank r (F034 handles m<=a). Perfect subfamily: a>=4, 1<=k<a/2, m=a+k, gcd(m,3)=1, t>=6a, mt=2-a mod 3; b=mt,c=(3a-m)t-a+2,r=mc/3. All three orientations fail prior disjoint local-mark budget with m_i<=min(external dimensions). Not a novelty claim against all known methods.
- Proof [F035_OVERMARKED_THREE_SLICE_20261202.md](friedland-research/F035_OVERMARKED_THREE_SLICE_20261202.md), commit 9434c92b6e5f42ac7988e5d243bc3e6594a4dcc0, blob ebccd3429f8d9a001e4dc52a5531dff2a22ee2b8. Exact check scripts [single](friedland-research/verify_friedland_overmarked_three.py), commit fd132652e7d72b927cd03e66691d8b43d67d92ee, blob 913fa1578b51e002c793513570414ed1bb0c6d1b; [general](friedland-research/verify_friedland_overmarked_three_general.py), commit d41bcd4f39ac496672a4a74974e36deb4b4f857a, blob d476b6bcf01e076eb65be97239f3520f8d178699. Four arithmetic identities candidate [OvermarkedThreeArithmetic.lean](friedland-research/OvermarkedThreeArithmetic.lean), commit 43fb50765b6b10aebccbb834c1959be2be638404, blob 053f437ac179cb50c96193483fe26d31b9ffedcc. All four files re-fetched successfully.
- Verification: Python 3, NumPy 2.3.5, Numba 0.65.1, exact GF(101), GF(1009), original derivative matrices and prefix ranks. Run `python verify_friedland_overmarked_three.py` and `python verify_friedland_overmarked_three_general.py`. Single-double check 100 local tests, 7 global common-factor cases, 2178 arithmetic cases. General check 1488 exact tilings, 294 local full/prefix tests, 4 global common-factor formats (5,21,21;r49), (6,32,36;r96), (8,30,36;r120), (9,44,57;r209). Local tests overlap. First global loop hit invalid congruence (a=7,k=2); corrected and completed remaining valid global cases separately. Some fixed epsilon/delta choices singular; nonzero parameter search succeeded. Logs and extended proof in local ZIP friedland_overmarked_three_20261202.zip (SHA256 d05c9d454757284f8bf42d4a282ecfbe85a4f543eb8aa0ced627077c8dca0153). Log SHA256 0dbf1ac25f15d91592d3a59c358f99534f3e45e622714f0645c1901513828aba and a6f85abf991027cc0e73a635cf3c22bd817984ce4c30bb04fdfff0682e4e7dc6. Exact finite checks are not substitutes for universal proof. No Lean/lake locally; candidate not compiled, no axiom audit.
- Start audit: upstream main f482eda5d34e32bbb910ba044208bdc26e4cd5bf, fork main 2c51b93c40315f0d44015065a3363a1ce9b3503f; both CONTRIBUTING_AGENTS.md blob 228cc50c53b5296ba6ca69d9d7fd5c90efa884f2; upstream R3 blob 76e3cefaec3b6b47421241f4b27a01e9a56e0ac8; shared ledger/index read, F034 and preceding work inspected. #168847 open head e96d78c85571b33cf07db09c5a7b1ea439193497, reduction blob a3d311e1d658eb9eeb4efeaaf846732b3ee5b321; its many_triad_third accepts arbitrary m given local span witness, so provides a proposed exact formal gluing target. H1 (a=m=4) paper-covered by F034, not Lean-accepted here. #169348 open/unmerged, head 8d17c3c15051e77a943e28d1aa026e2736fbb73d; fork #16 open/unmerged; #36794 merged; #110046,#130198 open. CI 46203442290 success for conditional 7-slice closure only; new theorem not covered. Research branch list 52 names returned (paginated); not all old branches re-audited. No official PR altered.
- Remaining: general n>=4 overmarking; m>b; arbitrary rounding, shared-point rank (F026/F027), 7-slice exact seeds; formalize local theorem and gluing to actual IsGenericRank; execute Lean and audit standard axioms. Original conjecture unresolved.


## 17. 2026-12-02 手動 F-035 — 大域的直接摂動による無限族・任意配置の正確な方程式予算

**M（制約付き形式に対する一般数学証明）＋C（有限検算）、元予想O、Lean P。** [証明全文](friedland-research/F035_GLOBAL_DIAGONAL_PERTURBATION_20261202.md)、commit `73f5139e8a514f33f2b67df232e9361caf964314`、blob `ca30a038a674b438b73e949524e15efdecf19dfa`。F031/F034の局所存在補題に依存しない。

- 任意k≥2,A,B≥1、a=kA,b=kB,r=kAB、1≤c≤A+B+floor((A+B−2)/(k−1))でr点の**元全テンソル接空間全射**を直接証明。対角群の点の両因子を全群へ同じ局所添字で摂動し、余核の有理関数をεの最低次で解析。各非対角セルへの不足w=max(0,c−A−B)個のVandermonde評価を巡回配分 ((k−1)w≤A+B−2) し、全位置で共通の係数を非零多項式積で選択。k−1|(A+B−2), c=(k(A+B)−2)/(k−1)ならrが期待階数と一致。k=3,A=B=m≥2で(3m−1,3m,3m)のgrank=3m²。奇数m≥3は旧F034分割条件がどの軸でも失敗するため、大域法が無限族の分割障害を越えることを証明。文献上の新規性は主張しない。
- 任意のrセル格子配置Sに対し行列次数d_i,e_j、初期余核D=sum_missing max(0,c−d_i−e_j)、同じ行/列の順序付き既存点ペアの一次摂動方程式数E=sum d_i(d_i−1)+sum e_j(e_j−1)。恒等式 E−D=r(a+b+c−2)−abc−sum_missing max(0,d_i+e_j−c)。期待rで3≤a≤b≤c,c≥10なら均衡次数配置によりd_i+e_j≤c、従って方程式数不足は生じない。ただし共有される係数差と同じzの評価の独立性は全形式で未証明。一次摂動行列単射は十分条件であり必要ではない。
- 実行済み：対角大域構成の8形式GF1009で元Jacobian全階数、2形式GF1013再検算、7つの大きいパラメータで全一次行列検算。任意配置の15形式では11全一次階数、(6,6,6)216/216、(7,8,9)504/504、(8,9,10)720/720を元行列でも直接確認。失敗(3,3,3),(3,5,5)に加え(5,15,35)最大495/545、(6,18,49)最大1026/1071（試した配置・係数に限る、原予想の反例でも一般一次法の不可能性でもない）。会話添付ZIP `FRIEDLAND_F035_GLOBAL_PERTURBATION.zip` SHA256 `d888cc3600f22dc9386cc3967e61701d6271516a2622f94fe54eb3f768372ba1`、6ファイル、CRC/manifest検証済み。実行コード・ログSHAは証明ノート参照。Leanなし、公式PR変更なし。
- **残る核心：** 一般のa,b,rに対して全体の一次摂動行列単射、またはそれに代わる全形式の大域構成を確立。特に非整除形式・非均衡に近い形式。局所補題追加や有限検算の件数を完全証明と混同しない。


ID clarification (2026-12-02): F-035-local refers to the overmarked three-slice theorem (historical filename F035_OVERMARKED_THREE_SLICE_20261202.md); the concurrent manual F-035 global diagonal perturbation record is distinct and preserved. Both are restricted mathematical results, not a full proof.


## 18. 2026-12-02 手動 F-036-global — 高密度・非均一長方形欠損の大域的直接構成

**M（一般数学証明、制約付き形式）＋C（厳密有限検算）、Lean P、元予想O。** [証明](friedland-research/F036_GLOBAL_COMPLEMENT_RECTANGLES_20261202.md)、commit `ec0eaee482d263d68b83ebce518b37b7bfde5129`、blob `4e91c746a71ecc79188c175db82b1afc01a55160`（読戻し確認）。F031/F034の局所存在定理には依存しない。文献上の新規性は主張しない。
- 行列格子全体を `I_g,J_g`（サイズ A_g,B_g≥2）に分割し、各 I_g×J_g だけを空けたr=ab−Σ A_g B_g点を用いる。任意の外部行/列→各空き長方形の循環局所添字写像F_g,G_gに対して、d_u,e_vを占有次数、m_g(i,j)を両写像がi,jである外部・外部占有点数とする。`N_g(i,j)=a+b−A_g−B_g+Σ_{F_g(u)=i}(d_u−1)+Σ_{G_g(v)=j}(e_v−1)−m_g(i,j)+m_g(i−1,j−1)`。**全c≤min N_gでr点の元3軸接空間全射**。元の第一摂動εによる式を第二摂動δで連動させる。重複評価に対応する4つの元方程式から `δ²(αβ'−βα') L_(i+1,j+1)(z_t)=0`、係数は同一の共通変数系で非零多項式積により選択可。δ=0の先頭係数に対しN_g個の相異なるVandermonde評価が得られ、全消去。δ,εとも有理数の非零特殊化が存在。
- 同一サイズ A,B≥2 のk≥2群では `a=kA,b=kB,r=k(k−1)AB,c≤(k−1)(k(A+B)−2)`。最大幅で期待ランクと一致。δ=0で各欠損セル (k−1)(k−2) 次元不足、四式消去がこの重複を全て解消する。
- 非均一サイズ：各異なる種類の個数t_hが他の種類の面積A_gB_gの倍数なら、全循環シフト対を均等に配分し `N_g=2+(r−a)/A_g+(r−b)/B_g`。従ってc≤min N_gで成立。例：任意t≥1で **grank(30t+12,30t+18,750t²+665t+139)=900t²+828t+180**（2×3を6t個、3×2を6t+6個、slack=36t+36）。またA,B≥2,AB|tならt個ずつ(A,B),(B,A)でN=t(A+B), r=N²−2tAB,c=(t(A+B)²/(AB)−2)(N−1)の完全次元系列。第一の厳密長方形系列は同じ2軸を均一な空き長方形へ分けるF036均一法やF035対角法と異なる項数を持つ。
- 必要条件も証明：このdisjoint-hole supportの一次摂動ではc>N_gならhole gの方程式数E_gが余核次元D_g未満。Σ A_g B_g N_g=r(a+b−2)なのでperfect形式では全hole予算が一致する必要がある。例えばa=5かつ全hole高さ≥2ではr≤3bゆえ(5,15,35), r50に本定理は適用不可。元予想の反例ではない。
- 実行済み：GF1009の元Jacobian4形式 (4,4,6) 96、(6,6,20)720、(6,9,26)1404、(8,8,42)2688 すべて全行階数。均一余核検査10件（8固有形式＋GF1013再検算2件）、12×12×110まで。非均一(12,12,77),r112は4個の472×472の元一次摂動余核行列すべて可逆、別逆順RREF一致（元11088行Jacobian直接計算とは区別）。厳密長方形系列t=1,2,3,5,10は写像・整数個数の検算。旧(5,15,35),(6,18,49)は全3軸順とcurve/random z、各3配置で試すも不足（原向き最高495/545,1026/1071）。1件初期z偶然特異は棄却・再生成。一般の一次摂動の不可能性は主張しない。
- ローカル成果 `FRIEDLAND_F036_GLOBAL_AUDIT.zip` SHA256 `a1da1282985db1d8f8f357e43ae093c226d0266bd9cd0fd079ab434813ab99ab`、10ファイル（manifest込み）、CRC/SHA256照合済。完全原稿 `FRIEDLAND_F036_GLOBAL_THEOREMS.md` SHA256 `539f6e4b81c2e52102a4b8cf8ed141d09aaa77f98f9a1d808e26e42a85d129d9`。コード3本・依存2本・実行ログ3本あり。Lean/lakeなし、新規Lean受理なし、公式PR変更なし。
- **残る全体問題：** 任意の期待ランクでdisjoint-hole supportが存在するわけではない。重なる空きセル・長方形を含む大域的構成、または一般の高次摂動を用いた全形式のrank証明を優先する。有限検算追加を完了と見なさない。


## 19. 2026-12-02 手動 F-037-global — 全支持配置の一次摂動障害と、障害を越える無限族の完全幅証明

**M（一般数学的障害・反復増分・全幅の証明）＋C（実係数有限証明書）、Lean P、元予想O。** [証明](friedland-research/F037_GLOBAL_OBSTRUCTION_AND_GROWTH_20261202.md)、commit `0cfd9891d561cbcf9aace0d5e314c83b42c63871`、blob `09d3df66246587e66d54a23c52e2144a2358938f`（読戻し確認）。F031/F034の未形式化局所一般定理には依存しない。文献上の新規性は主張しない。
- F035の**指定された一次摂動方程式系**について、任意のr点座標格子支持と列占有次数e_jに対し、核次元 ≥ max(0,Σ_j G(e_j)), G(e)=max(ac−r−(a+c−2)e,−e(e−1))。列集合Jへ双対残余の支持を制限し、作用可能な同一行ペア方程式と同一列ペア方程式の数を比較する。3≤a≤c,c≤r≤2c−aではGが離散凸なので、列次数均衡時が最小。**(5,15,35),r50では全格子支持で核≥50、(6,18,49),r75では全格子支持で核≥45**（短い2軸の向き）。係数変更・支持変更のみでは解消不可。この指定方程式系の障害であり、別軸や高次摂動や元予想の反例ではない。無限族(5,3t,6t+5),t≥3では核≥4t²−10t、(6,18+66k,49+150k),k≥0では核≥(3+11k)(15+125k)。前回の有限失敗例を一般の証明で説明した。
- 各点ラベルの評価方程式は、空きセルと利用可能な行列端点のマッチングで最大階数を計算できる（固定ラベルの一般係数）。全残余行列に対するセル→セル/ラベル→方程式の容量付き最大フローはrankの上界（Cauchy–Binet）。試行支持で475/545,495/545,1026/1071の上界。全支持の上記代数障害とは区別。フロー飽和が十分との主張なし。
- **別の大域的証明：** m個の標識点の中央因子をe_sとする局所双対は ⊕_s N_s ⊕ U^(b−m)（UはH(x_s,z_s)=0全s、N_sはその点で両方向変分も消す）。同じ標識因子を固定し、基底局所問題(a,b0,n;r0,m)を全射とし、新しいp列でq個のzero-third dummyの評価 U^p→(C^n*)^q が単射なら、全l≥0で(a,b0+pl,n;r0+ql,m)を全射とする。旧列は基底で消え、新列は増分で消えることを反復。全体の各ブロックの非零小行列式を共通変数上の積とし、互いに素な標識点割当を同時達成。固定有限開始・増分証明書による真の無限幅証明。
- GF1009で3組の基底＋増分を同じ標識係数で直接検証： (a,n,m,b0,r0;p,q)=(5,6,20,30,40;6,10),(5,9,30,36,50;6,10),(6,6,25,50,75;6,11)。元基底Jacobian 900×1640 rank900、1620×2500 rank1620、1800×4650 rank1800。増分の元方程式行列は180,270,216次の正方行列で全階数。縮約基底120,180,300次＋増分60,90,66次も全階数。同一literal係数でGF1013の縮約6件も全階数。小例(5,6,18;r20),(5,9,24;r30)は元Jacobian540×580,1080×1140全階数。全試行attempt1。
- **元のテンソル全体の結論：** 全t≥2で grank_C(5,3t,6t+6)=10t（偶数t≥4は幅6/20標識、奇数t≥5は幅9/30標識を1個と幅6/20標識、t2,3は実証明書）。全k≥0で grank_C(6,18+66k,50+150k)=75+275k（幅6/25標識、25k回増分）。期待階数は両方で整数に一致。完全次元端点c0からδ幅を落として(d+1)δ<D0 (d=ab−r,D0=a+b+c0−2)なら同じrの証明。Aのδ上限floor((9t+8)/(5t+1)),Bのδ上限floor((71+216k)/(34+121k))。**前回失敗の2形式 (5,15,35),(6,18,49) をそれぞれ50,75項で数学的に解決し、無限族に拡張。** 全形式の結論ではない。
- 実行済みローカルファイル `FRIEDLAND_F037_GLOBAL_PROOF.zip` SHA256 `5b1b1840a0a5586a185a6f034456539dd836833cbe612b21f84f9aa4682c58fe`、8ファイル、ZIP CRC/全マニフェストSHA256照合済。完全原稿 `FRIEDLAND_F037_GLOBAL_OBSTRUCTION_AND_GROWTH.md` SHA256 `61bd7859ff9fd8863d32886f2102646cf477c433e7e24a6689383b1a27ced104`。実行 `python friedland_f037_extension.py --full` と `python friedland_f037_small_and_independent.py` (NumPy+Numba)。literal係数JSON・ログ・ハッシュは証明ノートと添付ZIP。Lean/lake未実行、公式PR変更なし。今後は増分開始条件を個別に列挙するだけでなく、任意の比率・任意の丸めを扱う共通構成の証明が必要。


## 20. 2026-12-02 手動 F-038-global — ユークリッド最適増分と2標識帯の全次元証明

**M（一般数学定理）＋C（厳密回帰検算）、Lean P、元予想O。** [証明](friedland-research/F038_EUCLIDEAN_INCREMENT_TWO_BANDS_20261202.md)、commit `a4ba752f18e247b713ab46cfc89272da4c454ff7`、blob `726f9ad12cbeffb0242d55d9e753ef0e4b32944b`。F031/F034の未形式化局所定理を仮定しない。
- 任意d=an−m≥n, g=gcd(d,n), p=n/g,Q=d/gに対し、総重みd、各組の重みn、各項p回出現、組数Qの整数配分をユークリッド算法で構成。重み数F(d,n)は商の和。F≤a（または別の有効なa項以下の配分）のとき、行別Vandermonde共変ベクトル空間と実際のmarked/dummy rank-one因子で、元の混合正方行列mp+nQ=anpの全射を証明。基底と増分の共通標識因子は非零小行列式の積により同時選択可能。よって基底があればp列/Q点の最適増分を任意回繰り返せる。
- 全n≥3,a≥n+1、h=0,1、m=(a−1)(n−1)+1−h,B0=m+h,R0=m+haの局所標識問題を、**有限探索なしで**証明。格子mark x_ij=e_i+j e0,z_ij=f_j+i^j f0のN_sを明示。h0では原点markで全て消去。h1では余核各1次元、a個のdummy (e_l,v_*+Σ_{s:i(s)=l}v_s,0)を置き、巡回割当i(s)=1+((u−1+v) mod(a−1))。各行のn−1個の未知数を差Vandermonde行列で消去。a−1≥nが必要。これにより基底・増分の双方に一様な存在証明。
- **元全テンソル：** 全n≥3,a≥n+1,b≥a,n|b、h=0,1、m上記、d=an−mでc=m(a+b−2)/dが整数なら grank_C(a,b,c)=mb/n。F(d,n)≤aの算術証明、d(c−B0)=n(r−R0)で最適増分に一致し、b/n個の幅nブロックを共通非零多項式で結合。特に全奇数n≥3,L≥2の(a,b,c)=(n+1,nL,(n−1)(n(L+1)−1)/2)でr=n(n−1)L。各形式はordered critical、等階数plateauも射影で成立。文献上の新規性は主張しない。
- 実行済み：1425整数配分、4602行予算。GF1009/1013で(a,n)5組、h0/1の元基底20行列と混合増分20行列、全階数。旧F037の3増分も両素数で全階数、(6,6,25)には短い6項配分(3,3,2,1,1,1)を明示。旧3増分の存在は有限探索不要になったが基底全てを置換したわけではない。全元Jacobian(5,9,18;r27)810/810,(6,10,28;r40)1680/1680。検証ZIP `FRIEDLAND_F038_GLOBAL_PROOF.zip` SHA256 `0626d9250870f6a06c9a219078c2ceb825e28b045c9fcbfe06e2fa8a7f47602d`、4ファイル、manifest/CRC一致。完全証明SHA256 `4b00fd3c007b4ed5289406de7c14a7b14e12127b0c5866dad8ca7c619670853b`、コード・ログハッシュは証明ノート参照。
- **残る課題：** 一般h≥2の基底と任意の比率・丸め。欠けた格子の単純な座標基底残差は変分で見えない場合があり、より一般の摂動・共通選択が必要。元予想全体の証明、Leanカーネル受理なし。公式PR・定期タスク変更なし。


## 21. 2026-12-02 手動 F-039-global — 増分丸めの完全な相互帰納と二軸成長

**M（数学的証明）＋C（厳密有限検算）、Lean P、元予想O。** [F-039証明](friedland-research/F039_ROUNDED_PACKING_TWO_AXIS_GROWTH_20261202.md)、commit `cdafff37ed40f7fc0820c06db90971b87eddbab1`、blob `84f619d105bb7e24b1e68451bdf3537843df77f1` 読戻し確認。F038の明示h0=0,1基底を用いる。文献上の新規性は主張しない。
- 任意d≥n≥1,q≥p≥1で、dp≤nqなら総重みd、各要素p回出現、q組、各組重み≤n、重み数≤ユークリッド商和E(d,n)の配分が存在。dp≥nqなら同じく各組重み≥n。d=kn+sの非自明ケースでk−1個の重みnを除き、(n+s,s,t,q') (q'=q−(k−1)p,t=q'−p) の逆向き問題へ帰納し補集合を取る。上下の相互帰納で任意幅・端数を証明。
- d=an−m≥n,E(d,n)≤aなら任意p≥1,q≥0の真の混合行列が達成可能な最大rank min(anp,mp+nq)。各行のVandermonde空間をp個の出現時点で独立に補間し、各組の加算写像を単射/全射にする。q<pは重みnの1行を使う。**任意増分pにq=ceil(dp/n)項で足りる。** 任意の既存固定標識に対する主張ではなく、基底と増分のrank-open条件の積で共通標識を選ぶ。
- n≥3,A0≥n+1,h0=0,1,m=(A0−1)(n−1)+1−h0,B0=m+h0,R0=m+h0 A0,d0=A0 n−m。F038基底から任意B≥B0に R_B=R0+ceil(d0(B−B0)/n) 項で局所全射。さらにA=A0+Pを任意に増やすと、d'=Bn−mの行予算E(d',n)≤Bが成立し、Q=ceil(P(Bn−m)/n) dummyで新第一座標を全射化。両軸増加で合計R_B+Q。n|Pmなら正確なceil(((An−m)B−m(A−2))/n)に一致、それ以外は最大1項の上乗せ。b=nL,c≥B0,r≥mLかつr≥R_c+Qなら元3軸全射を共通非零多項式により結合。期待rと一致する場合は一般階数も一致。
- **全端数幅族**：n+1≤A≤(n−1)^2、b=nL≥A、A0=A,h0=0,1でc=floor(m(A+b−2)/d0),r=mL。d0²≤An²より完全次元端点の端数を落としても期待ceilがrのまま。従って端点が整数でなくても成立。**h無界族**：n≥4,2≤q≤n−1,L≥n、A=n−1+q,b=nL,c*= (n−1)(A+b−2)/q,c=floor(c*)。c*整数またはq²≤Aならgrank(A,b,c)=n(n−1)L。h=(q−2)(n−1)+1。任意hすべての証明ではない。
- 実行：48,000厳密配分、GF1009/1013の各98件（計196）の元混合行列全最大階数、118,332整数幅検査（114,932端点非整数）、2,110完全次元・1,596十分な丸め条件算術検査（重複あり）。(6,12,16),(7,15,26)の元基底/増分/組上げ各2素数で4件完了、元全体(6,12,16) GF1009 1152×1224 rank1152。追加の大きな(10,36,44)は200秒制限で中断、成功主張なし。既定検証から除外し--largeを任意に指定。ZIP `FRIEDLAND_F039_PROOF.zip` SHA256 `4be298149e1ca065e4bc23f5f85430c18dace3b9e16c18d948a0aefb5159c5cd`、CRC/マニフェスト成功。完全原稿SHA256 `44d46c554810fcd6e8fe4e3e5d6c8132053e834c7dec2f5840cb730b16992bb8`。コードとログのハッシュは原稿参照。Lean/lakeなし、公式PR変更なし。
- **残る核心**：任意mは小さいA0のh0=0,1基底から到達可能とは限らない。両方のceilが1項余る場合、分割予算が不足する場合、E(d,n)>aの一般構成を解決する必要がある。元予想全形式とLean未完。


## 22. 2026-12-02 手動 F-040-global — 共有dummyによる二軸丸めの厳密解消と過剰標識障害

**M（数学的証明）＋C（厳密有限回帰検算）、Lean P、元予想O。** [F040証明](friedland-research/F040_SHARED_ROUNDING_OVERMARK_OBSTRUCTION_20261202.md)、commit `bc7f633ead673f697f8a10bf9e4c81c8de84b3e3`、blob `c7a33b61ed066e305805e2fd95616e043d2a328e` 読戻し確認。joint growthはF039に依存しない。過剰標識の最大階数公式の達成にはF038/F039を用いる。文献上の新規性を主張しない。
- 旧A×B×nのm標識・R0項の全射を仮定し、a0=min(A,B), d=a0*n−m=kn+s≥n,0≤s<n、s>0なら k−1+(n+s)/gcd(n,s)≤a0 とする。任意P,Q≥0で **(A+P)×(B+Q)×n** がR0+PQ+ceil((Q(An−m)+P(Bn−m))/n)項で全射。2軸の増加を分けてceilする場合の1項過剰をこの条件下で完全に除去。共通重みlistをk−1個のnと(n+s)/g個のg (g=gcd(n,s))で作り、長い旧軸はn重みを追加。各項を新軸幅回繰返し、循環列をn/g個ずつ切るため最後だけ部分group。両残余が正で和≤nなら最後の2groupの共通g項集合を互いに素に選ぶ。Vandermonde評価の残余像は交差0。最終2dummyを1つの実rank-one pair (xH+xV,yH+yV,0)に合成し、交差項は既に張った旧coreと新cornerに限られる。共通標識変数におけるbaseとjoint stripの非零minor積で同時達成。s=0はn重みのみ。任意mのbase存在までは仮定。
- **元全テンソルの無限族：** 全t≥0で grank_C(7,15+30t,22+33t)=55+110t。旧6×11×3,m=R0=11のgrid+origin明示base、P=1,Q=11+33t,dA=7,dB=22、両余りは2,1、行条件5≤6。幅3ブロック5+10t個へ11標識ずつ割当、共通非零多項式で同時全射。完全次元恒等式を満たす。**同じ開始・分割の別々のceilでは56+110t項、共有では55+110t項。** 他の全構成で失敗するとの主張なし。
- **過剰標識領域の厳密最大階数：** a≥n+1,n≥3,B≥m≥m0=(a−1)(n−1)+1,R≥m,d=max(0,an−m),q=R−m なら真のmarked tangent最大rank=anB−max(0,d(B−m)−min(n,d)q)。独立中軸標識でN_s=0 generic（各sを含むgrid+origin m0部分集合で証明、非零minor積）、Uの次元d、残余U^(B−m)。d≥nではd≤a+n−2からE(d,n)≤aを証明してF039の混合行列最大階数を適用。d<nではUを1行d次元空間とする特殊化で評価を単射化しmin(q,B−m)列処理。generic rank-open交差で達成と上界両方。特にm0<m≤an−nの完全次元局所予算では **必ず余核m(m−m0)>0**。従来の期待次元式を全mに一般化することは偽。
- F037の既証明族 (5,3t,6t+6),r=10t,t≥2 について、旧幅3の互いに素な分割は各幅3blockで10標識が必要、合計から必ず10標識ずつ。m0=9,d=5で最大でも余核10が全tで残る。より広い6/9幅を使ったF037は矛盾しない。全形式を閉じるにはmの局所条件を列挙するだけでは不十分。また別のmixed-mapでm≤nならexact max rank=(n−m)min(q,ap)+m[p+min(q,(a−1)p)]（独立z標識のslice別rank）。(a,n,m,p,q)=(3,4,2,4,10)で44/48。Euclidean row-budgetを無条件に消すことも不可（通常のm≥nの領域外の例）。
- **実行済み検算**：23790整数配分、うち6520共有。GF1009/1013の6形式×2＝12個の実Jacobian strip制限全行階数、6×11×3 base各198/198、1001整数恒等式、7×15×22の全5ブロック各462/462（GF101、同一因子）、元全Jacobian **2310×2420 rank2310**。過剰標識138個の元Jacobian検証、両素数で全て厳密最大rank、F037の幅3 t2,3,5は260/270,350/360,530/540。NumPy2.3.5,Numba0.65.1の整数剰余消去。全証明は有限検算の外挿ではない。ZIP `FRIEDLAND_F040_PROOF.zip` SHA256 `4755c7882d049fe9513c1abaea86ea744b3e1bd916230fdee7884d54c4fae334`、7 entries、CRC/manifest成功。完全原稿 `FRIEDLAND_F040_SHARED_ROUNDING.md` SHA256 `55842533e45755c49d1ca158fd65075c6ba32e4938b5538951027d31f5403e5a`。コード・ログハッシュは証明ノートに記載。Leanなし・新規受理なし・公式PR/定期タスク変更なし。
- **残る核心**：任意m<m0の開始条件、joint row-budgetを緩める構成、共有/重複標識の全体結合と全critical形式を覆う証明。過剰標識最大階数の障害を明示したので、誤ったuniversal local formulaから完全証明を主張しない。元予想未解決。


## 23. 2026-12-02 手動 F-041-global — 小さい共通整数配分で全F038基底の二軸丸めを解消

**M（数学的証明）＋C（厳密有限回帰検算）、Lean P、元予想O。** [F041証明](friedland-research/F041_SMALLER_COMMON_PACKING_20261202.md)、commit `860fc0e36d596da0b83dfab84ccb8affc1923b95`、blob `51ba1ef153989ee63656326f7664465bbd458223`（読戻し確認）。F040の共有dummy原理を拡張、F038のh0=0,1基底を利用。文献上の新規性は主張しない。
- 旧A×B×nのm標識R0項の全域性を仮定し、a0=min(A,B),d=a0*n−m=kn+s≥n,0≤s<n。s=0またはs>0で **k+n/gcd(n,s)≤a0** なら全P,Q≥0に対し(A+P)×(B+Q)×nがR0+PQ+ceil((Q(An−m)+P(Bn−m))/n)項で全域。旧F040の行予算k−1+(n+s)/gcd(n,s)を改善。s>0ではceil(m/n)≥n/gcd(n,m)と同値、m≥n(n−1)+1なら自動（d≥nは残る）。
- 共通重みlistはk−1個のn、1個の重みs、K=n/g個のg（g=gcd(n,s),j=s/g）。幅LでjL=Kf+rhoとし、f個の全small group、任意rho個のsmall itemの最終部分group、L個のheavy groupを使う。small item iのheavy group出現数L−f−1_{i in partial}は0..L、合計(K−j)Lなので連続循環割当で各heavy groupにK−j個、全重みn。最終部分集合任意。両端数が正で和≤nなら互いに素なsmall部分集合を選び、Vandermonde像の交差0を用いて2dummyを1つの真のrank-one pairに合成。交差項は旧coreと新cornerに限る。共通marked変数上のbase/strip非零minor積により同時達成。
- **F038基底すべてに適用**：n≥3,A_*≥n+1,h=0,1,m=(A_*−1)(n−1)+1−h,B_*=m+h,R_*=m+hA_*。d=A_*+n−2+h、k=1の例外A_*=n+1,h0=0ではd=2n−1、k+K=n+1で成立（旧F040は不成立）。k≥2も一般算術で条件成立。従って任意A≥A_*,B≥B_*のmarked tangent全域最小項数が **ceil((nAB−m(A+B−2))/n)**（必要性は次元下界）。F039の最大1項の二重丸めを全F038基底の成長範囲で解消。任意mの基底を証明したわけではない。
- 大域的混合幅十分条件：b=Σ n_i,n_i≥3、各A_{*,i}≥n_i+1,h_i∈{0,1},m_i=(A_{*,i}−1)(n_i−1)+1−h_i。a≥A_{*,i},c≥m_i+h_i,Σm_i≤r、各 n_i*r+m_i(a+c−2)≥acn_i なら期待r項の元3軸全域性。全ブロック共通係数を非零多項式積で選ぶ。全形式で分割が存在するとは未証明。
- **旧joint row条件を越える無限族**：n≥4,1≤P≤n−3,K0≥1、m=n(n−1)+1,a=n+1+P,D=n(P+2)−1,T=nK0+1−P,b=DT−a+2,c=mT,r=mb/n。ordered critical,完全次元、n|b。幅PとQ=c−mの両余りn−P,Pで共有により同じ基底から1項節約、旧行条件2n−1>n+1。さらに全t≥0で grank_C(7,15+10t,30+15t)=63+42t、旧別々ceilは64+42t。前述と同様の基底と共有構成。過去他方法との重複はあり得る。
- **今回実行済み検算**：56,480整数配分、17,841共有、9,960旧予算不成立、5,626全旧基底の予算算術、13,968完全次元族の算術。GF1009/1013で各6元strip制限行列、各3元grid基底行列全行階数。7×15×30,r63の共通係数による3ブロック各rank1050、元全3150×3276 rank3150 GF1013を実行確認。検算は外挿でない。F041コードはF040のJacobian/整数消去を再利用、配分は独立新実装。ZIP `FRIEDLAND_F041_PROOF.zip` SHA256 `a60c42f66543385689d837573ddf83e03bcaeea63c0bef3f7dd3655b31d4e3e2`、6 entries、CRC/manifest一致。完全原稿SHA256 `1801e9db2a0adf49febd124ff6037d3c715a0e704aa149a144a14e93d04f5269`、再現コード/ログのハッシュは証明ノート参照。Lean/lakeなし、新規受理なし、公式PR/定期タスク未変更。
- 残存：任意mの開始条件と重複標識の全体結合。例えば幅5,a=8,m=22は今回の行予算を満たすがm≡2 mod4でF038基底の成長条件からは得られない。完全次元(8,30,44;r132)をこの特定の幅5方式で証明するためにはこのmの基底が必要（他方式での成立・未成立は主張しない）。元予想未解決。


## 24. 2026-12-02 手動 F-042-global — 全形式の余核幾何・正確なGale同値・一様な構成上界

**M（任意次元の数学的証明）＋C（厳密有限回帰検算）、Lean P、元予想O。** [F042証明](friedland-research/F042_GLOBAL_ANNIHILATOR_GEOMETRY_20261202.md)、commit `3082cc27e234c94655fe72b2ef46cde299cd2d2a`、blob `3de8476223e923a028bb01ec9267b23bca768bd3` 読戻し確認。原論文 arXiv:0805.3777 と現行 FormalConjectures.Arxiv.«0805.3777».TensorRank.isGenericRank_of_le_critical の対象を再照合。§1–4は先行標識定理に依存しない。§5–6のみF031/F034の紙上証明に依存（Lean未受理）。文献上の新規性・最適性は主張しない。
- **全形式の正確なGale同値**：c≤r≤ab、一般位置のrank-one pair span S、V=S^⊥ (d=ab−r)、N_i={M∈V:M(x_i,−)=M(−,y_i)=0}。Zの列z_iがC^cを張り、Gの行がker Zの基底 (h=r−c)。元3軸接空間の双対余核 ≅ ker Φ、Φ:⊕N_i→V^h, (M_i)↦(Σ_i G_ji M_i)_j。H(z_i)=M_iとker Zでの因子分解による双方向の厳密証明。critical期待rではq=d−s,s=a+b−2、Φ列rq・行hd、差hd−rq=r(s+c)−abc。一般Gは実際のZから実現可能。独立な任意部分空間に置き換えていない。
- **全部分集合の厳密intersection dimension/min-rank profile**：任意I,k=|I|,u=(a−k)_+,v=(b−k)_+,t=r−kに対し一般位置で dim ∩_{i∈I}N_i=max(0,uv−t)。uv>tならその非零行列の最小rankは min{ℓ∈[1,min(u,v)]:ℓ(u+v−ℓ)>t}。商空間の残りrank-one評価は座標特殊化で最大独立、projective rank≤ℓ determinantal variety 次元ℓ(u+v−ℓ)−1とt個の独立評価incidenceで低rankを排除し、逆向きはprojective dimension theorem。全有限部分集合・階数の非空Zariski開条件は同時成立。有限体でのmin-rank公式を主張しない。
- **任意critical期待rの全平坦化rank1障害を無条件排除**：任意軸置換(u,v,w)、p=r−w+1とするとrank1 dual H=M⊗ℓはp個のN_iの共通部分にMを含む。h_w=r−w,s_w=u+v−2,δ=uv−s_w−w、h_w≥wδ/(s_w+w)。p<min(u,v)の時 w(s_w−h_w−1)≥s_w よりδ−h_w(s_w−h_w)≤0、従ってintersection=0。全3軸rank≥2（例外形式でも成立）。N_iのmin-rank ρを用いてHのflattening rank α,β≥ρ、α=ρならr−w+γ≤u−ρ (γ=第三flattening rank)、βも同様。a≤b≤c≤2aなら全flattening rank≥floor((1−sqrt(3)/2)(a−1))+1。高rank余核は未排除。
- **全subset次元条件だけでは不十分**：商Q=(A⊗B)/S、U_i=rank-one行列接空間の商像、D(k)=dim∩N_i。必要条件 cD(k)≤(r−k)min(s,D(k)) は全critical期待rで成立。k≥r−c+1ならD=0、残りはD≤sで自明またはD=d−k(s+1−k)>sとcd≤rsで証明。既知欠損(3,3,3;r4)でも全成立。部分集合の次元条件を列挙しても非欠損性は従わない。大域研究対象Y_k=列M_i∈N_i、rank k のd×r行列のrowspace集合⊂Gr(k,r)。dim closure(Y_k)<khを全1≤k≤cで示せば一般Gが全て避ける（incidence、十分条件であり必要とは未主張）。Y1は支持≤hの座標空間のみ、rank1を閉じた。高rank層のdim制御未解決。
- **F034依存の強化**：q>0,K0=min(a,floor(d/q))≥3なら任意K0個以下のN_iは直和。j≥3のgroupにj−1第三幅、j標識、r−j zero-third、予算jq≤dにF034最大rankを適用、唯一の第三因子関係の係数は非零、Gale関係で直和。2個の場合d≤1.5s≤2s−2でintersection0。全generic配置の非零Hは第三flattening rank≥K0（活動列≥h+rankなので低rankと矛盾）、特にq=1,2では≥a。全q非欠損を証明したわけではない。
- **全critical形式に通用する構成上界（F034依存）**：C=c+(c mod2), B=(a−1)(b−1),s=a+b−2,R=ceil(abC/(s+C)),D=ab−R,w=floor(as/D),L=ceil(C/w), Rplus=min(B+1,R+ceil((L−1)s/(s+C)))。grank_C(a,b,c)≤Rplus。2≤w≤a,2L≤C≤wLのためL個の幅n_i∈[2,w]に分割、m_i=ceil(n_i(ab−Rplus)/s)≤a、sum m_i≤Rplusを算術証明しF034共通変数minor積で全域、C→c射影。B+1上限は既知境界。すべての形式に対する数学的上界であり期待rとの差が常に0とは未証明。文献上の改善・最適性は主張しない。
- **実行検算**：Python3.13.5/NumPy2.3.5による独立整数剰余消去。232,990整数形式(3≤a≤25,a≤b≤45,b≤c≤B)、3,993,030 quotient予算、698,970全軸rank1除外算術、205,918実整数分割（他は境界上限）。7形式×GF101/103の14元JとGale Φを独立再構成して核次元一致、670部分集合intersection次元検算。(3,3,3),(3,5,5)は両体でcorank1、その他5形式全域。有限欠損だけからC欠損とは推論しない。検算は一般証明の外挿ではない。ZIP `FRIEDLAND_F042_GLOBAL_RESEARCH.zip` SHA256 `07aba5aa81d40f8480de903d812cbaa8e009c1e1d4d202468a9dacc2937f5c7f`、4 files、CRC/manifest成功。完全原稿SHA256 `21b072f85ffecad70c7022d7b45221d1f900b22b122827c4054b8ade7081e8fa`、独立コード/実ログSHAは証明ノート参照。Lean/lakeなし、新規正式受理なし、公式PR・定期タスク未変更。
- **次の核心**：一般の高rank Y_k のincidenceを制御するか、任意critical形式で実際のΦ全列階数を構成する。局所条件や有限例の追加を原予想の完了として数えない。


## 25. 2026-12-02 手動 F-043-global — 微分剛性・高次Schur階数増加（前回429の復旧）

**M+C、Lean P、元予想O。** [F043証明](friedland-research/F043_DIFFERENTIAL_RIGIDITY_AND_HIGH_RANK_20261202.md)、commit `ad0c02d3d07b3a90940951ccee93adc866f97d5c`、blob `6183e0742f36bc839e54329dc695c6b51418063d` 今回読み戻し確認。前回保存成功したが台帳追記が429だったためここで補完。§1–3の数学定理はF034に依存しない。任意的bridge screenのみF031/F034依存。
- 一般最大rankでH∈ker J^T,v∈ker JについてH^T(dJ[xi])v=0。全点Hessian共通核の次元≥η=D+f(r−1)−f(r)（射影接空間D−1、D=a+b+c−2）。r≥max(a,b,c), r≤min(ab,ac,bc)かつ非全域ならrank増分≥1+2maxρ_i、ρ_i=各向き標識収縮の最小非零rank。従って前段不足≤1+2maxρ_iなら最終項で全域。前段rankを条件とする。
- 任意のfactor直線摂動J(t)=J0+tJ1+t²J2。初期rank R,pivot A0、左右核L,K。S1=L^T J1 K、S2=L^T J2 K−(L^T J1[:,C])A0^(-1)(J1[P,:]K)。S1の左右核L1,K1に対しrank J(t)≥R+rank S1+rank(L1^T S2 K1)。F035一次式とcomplete projected derivativeはmissing incident vectors独立なら一致。高次Schurは有限valuationで検出可能だが二次十分性は未証明。
- 3軸flattening rank k_iの同時incidence必要条件：P=k1k2k3+Σ k_i(a_i−k_i)−1 ≥ max_i[2rρ_i−(a_i−k_i)max(0,2ρ_i−k_i−min(k_i,λ_i))]。λ_i=未標識V_iの最小非零rank。任意形式の高rank候補を制約。全rank層未排除。
- GF101/103の12微分検算、8二次Schur検算（5×8×20:636+158+6=800、5×9×21:751+188+6=945、5×10×25:990+239+21=1250、3×5×5:63+10+1=74/75、双方の素数）。57,292候補rank triple中19,868除外、F042基本条件通過25,774中2,148追加除外（解決形式数ではない）。8,131形式でF034からの最終項bridge検査、89成立だが旧F034十分条件を越える形式0。ZIP `FRIEDLAND_F043_GLOBAL_RESEARCH.zip` SHA256 `7e29f91576efb1a9710c6c4172d35fde93ccfe91ed89f719f5f917b18755ba0f`、10 files、CRC/manifest成功。完全原稿SHA256 `5ef43049278cda696eeb37fe07c8ae4c858e5771256ecc2b3c9b2680b8957caf`。詳細な実行コード・ログhashはF043原稿。Leanなし、公式PR変更なし。高rank余核全排除・全形式の証明未完。


## 26. 2026-12-02 手動 F-044-global — 全標識数の一般normal span・Gale核の真部分空間条件

**M（一般数学証明）＋C（厳密回帰検算）、Lean P、元予想O。** [F044証明](friedland-research/F044_GALE_RIGIDITY_UNIFORM_NORMAL_SPAN_20261202.md)、commit `f1cab3dcb97b3cec806996b1523360e50640106b`、blob `ca2059efed80dc8993d9e2de698909d7ff9e3ea5`（読戻し確認）。F031/F034の未形式化局所定理に依存しない。文献および先行境界帯証明との重複はあり得る。
- 全Gale写像の微分剛性：一般最大rankでH=(M_i)∈ker Φ_G, L=(L_j)∈ker Φ_G^Tなら、G_jiを独立に微分して全i,jでL_j(M_i)=0。W=span_i π_i(ker Φ_G)に対しW^h⊂im Φ_G、ker Φ_G^T⊂(W^⊥)^h。hd≥rqで核が非零ならW⊊V。任意の特殊階数不足点で成立とは主張しない。
- **全a,b≥4のq=1 normal-line一様独立性**：r=B=(a−1)(b−1),d=a+b−1。格子 x_ij=e_i+α_ij e0,y_ij=f_j+β_ij f0、border normal vector n_ij=(1,−α列j,−β行i)、初期rank1+min(a−1,b−2)+min(b−1,a−2)。行iのxをεα_pj e_pで摂動し、二行cycle γ (Σγ=0) の微分はU=0,V=diag(β_i−β_p)Sγ、S_kj=(α_pj−α_pk)^2/(α_ij−α_ik),diag0。節点対の接近でεSが可逆2×2反対称ブロックへ退化、全サイズでS|1^⊥単射。長方形はβ差空間との和で欠損全充足（偶数サイズで第三β行利用）、正方形は一列y摂動と組み合わせ独立な2方向を供給。actual N_iの有理正規化と一次pivot eliminationでΣN_i=V。ラベル対称性による各d部分集合の非零minor開集合の交差で**任意d個独立**。特定特殊係数の全部分集合独立は主張しない。
- q=1の全hでrank Φ=min(r,hd)（独立なd以下の群とG座標特殊化）。従って全1≤c≤rにおいてr項の元接空間rank=min(abc,r(a+b+c−2))、c≤r−ceil(r/(a+b−1))で全域。期待rと一致する帯でFriedland成立。既存F013/F023等と重複し得る、新規全原命題解決数とはしない。
- **全a,b≥4,3≤r≤(a−1)(b−1)のnormal span**：ΣN_i=Vをすべてのqで証明。T=(a−2)(b−2)+2,d1=a+b−1。r≤Tなら任意3個がVを張る。3対を座標対にしてV0の許容セルは3つのrow/col消去空間の和、二者交差次元(a−2)(b−2)−1。残るr−3 scalar evaluationsを各交差で全射に取り、各summandのL値を交差を通じて移すgluingでker Lの和を証明。r≥d1ならB点へgeneric延長、V1のq1直線を任意d1個選び全V1、各N_iはV/V1にも全射なので任意d1個で全V。T≥d1−1ゆえ全rを覆う。
- **一般の残存Gale核の厳密制約**：hd≥rqかつ非零核なら各π_iの一般次元ellは対称性により共通。全N_iの和VとW⊊Vから必ず1≤ell≤q−1（各射影は非零真部分空間）。δ=dim ker Φ,σ=hd−rq,k=3 (r≤T)またはd1。δ≤r ell かつ σ+δ≤h codim W≤hk(q−ell)。q1は矛盾、q≥2の全排除は未証明。さらに1≤h≤floor(r/k)でGをk個以上の群に分け全Φ surjective、c=r−hで元subabundant rank=rD。特に全rのh=1,c=r−1。局所rank条件の追加ではなく全rの和空間構造。
- **実行済み**：NumPy2.3.5 exact GF1009/1013。9形式×2の18 line-span/derivative（全two-row cycle基底で実微分式一致、初回受理eps1でd達成）、元全Jacobian4形式×2=8（4×4×7:112,4×5×10:200,5×5×14:350,5×6×18:540）。一般N_iの25形式×2=50、各2group計100のspanチェック。既知例外3×3×3,3×5×5の4 Gale sampleで全左右成分直交、W次元3/5,3/8。特殊係数のgreedy群分け失敗（4×8 16/21等）を保存；generic独立性は別の数学証明。ZIP `FRIEDLAND_F044_GLOBAL_RESEARCH.zip` SHA256 `95e25147bac67e2ab67dddef640bdd404af46a809b9162ecf7f5b88aeed6e43a`、6 files、CRC/manifest確認。完全原稿 `F044/THEOREM.md` SHA256 `d28c54e6ebdaa98cf13c69b59fc8d40bee1bed11287e4e684d9462d1dd487d65`。コード・ログhashは証明ノート。Lean/lakeなし、公式PR・定期タスク変更なし。
- **次の核心**：q≥2の一般真部分空間射影patternを排除する理論。全normal spanだけで完全証明とはならない。11/25のBuczyński–Michałek arXiv:2611.34052は最大rankの漸近式であってFriedlandの厳密ceilingではない。元予想未解決。


## 27. 2026-12-02 手動 F-045-global — 構造的相殺の障害・左右Gale核・全形式の符号化同値

**M（数学的証明）＋C（厳密有限検算）、Lean P、元予想O。** [F045証明](friedland-research/F045_STRUCTURAL_OBSTRUCTIONS_TWO_SIDED_GALE_CODE_20261202.md)、commit `3b55909a996e1b81366625aa0b62542c9903f7ea`, blob `39eca349203be5f554b890790b16b820206dd5c0`（読戻し確認）。実normalの結論はF042/F044に依存、追加強化のみF034依存。抽象反例・同期曲線障害・符号化同値は独立。文献上の新規性主張なし。
- **抽象的な全奇数d≥5反例**：generic symmetric A、N_i=span(e_i,Ae_i)、r=d,h=q=2。任意Iでsum rank=min(d,2|I|)、任意WでΣ dim(W∩N_i)≤2dim W、generic hyperplane sectionの任意d−1本独立を同時に証明するが、正規化G=(1,t)の行列[I A;T AT]はodd skew commutator AT−TAによりrank2d−1。Hall全Wの証明はWに全N_iが入るF、座標lineのE0、他のline Uへ分けてE座標商を取り、generic symmetric principal blockへの任意diagonal perturbationのrank下界（determinantal codim>u）、小さいu=1,3は外部行/列で処理。kernel component span Wはgeneric d−2（weighted cycle Laplacian特殊化）、left component span dim2。片側A_ijだけ変えるとcofactor非零によりfull rank。**実Segre normalの反例ではない**が、全subset rank・全Hall・hyperplane-line独立性のみでは抽象Gale単射性を保証できない。
- **全形式に対する同期曲線障害**：第一第二power-vector nodes (alpha_i,beta_i) に共通bidegree(u,v)の非零消滅多項式FがあるとH=FQで元corank≥max(0,(a−u)(b−v)c−r(a+b−u−v−1))。同じnodesならF=X−Y、corank≥(a−1)(b−1)c−r(a+b−3)。任意の第三因子に対して有効。**全4≤a≤b≤cの期待rでこの差は正**を一般算術証明。独立nodes、高次powerの別構成は排除しない。distinct nodes,r≥a+b−1なら全annihilatorがX−Y可除で二種類line interpolationへ厳密同値。
- **左右Gale kernelの一般定理**：Phi:⊕N_i→V^h、Psi:⊕N_i^⊥→(V*)^c、rowspace Z=ker G。kerPsi≅leftkerPhi、dimkerPsi=δ+σ,σ=hd−rq=hs−cq。generic label symmetryの各block射影次元ell,muとfull-spark propertyから **δ≤c ell、δ+σ≤h mu**（F044のr ellを改善）、欠損なら1≤ell≤q−1,1≤mu≤s−1。W,U component spansは直交、双方次元2以上d−2以下。F042のD(j)=dim common N、E(j)=normal sum下界によりw(ell)=max(2,max_j(E(j)−j(q−ell))),u(mu)=max(2,max_j(d−D(j)−j(s−mu)))、w+u≤d。全許容ell,muのmax min(c ell,h mu−σ)で新しいcorank上界。optional F034で3≤j≤aのE(j)=min(d,jq)。一般q≥2を全排除はしていない。
- **任意形式の実factor product-code同値**：X,Y,Zをfull-column-rank r×a,b,cとし各colspace C_X,C_Y,C_Z。H↦T_ijk=H(x_i,y_j,z_k)はそのtensor productと同型。元annihilator条件は少なくとも2添字が一致するentryの全消滅。corank J=dim[(C_X⊗C_Y⊗C_Z)∩E_dist]、E_distは全添字相異なるentry支持。任意critical形式の独立generic subspacesでの所定消失pattern回復が元予想と同値。3r²−2r個のentry条件を数えるだけでは不十分。関連Brakensiek–Gopi–Makam arXiv:2107.10822,2206.05256の二軸/special parity結果を三軸へ誤適用しない。一般回復定理は未証明。
- **実検算**：8抽象行列(GF101/103,d5,7,9,11)、5,432全subset rank、odd symmetric defectと片側摂動full、hyperplane section全deletion、cycle W rank確認。GF5の5例各42,176全部分空間を列挙、最初4例はHall失敗、5例目literal matrixで全条件成立かつrank9/10。同期curve 6形式×2の12元J、全下界成立（5×7×16 r22 rank374/560, corank186）。7形式×2の14元J/左右Gale/diagonal-line code一致、既知例外2形式はcorank1、他5形式full。4,308形式の整数上界はF044表示2不等式単独より4308改善、F034追加1266改善、**新規ゼロ上界0件**。旧生上界はambientを超える場合あり、最良既知上界との比較ではない。同期算術298,392形式、min gap1。ZIP `FRIEDLAND_F045_GLOBAL_RESEARCH.zip` SHA256 `e877dcc7fe9eae701985de9140c3174b1efe386c74dc587a93cc802f081c7ee1`、7 files、CRC/manifest一致。原稿SHA256 `831570781d64def9ac50b9872bc2eb94c634a98b9c21cf385471b4405ebfe2b0`。コード/log hashは証明ノート。Lean未実施、公式PR変更なし。
- **次の核心**：全形式のactual Segre normalに固有の相殺排除、または三軸generic product-codeの所定diagonal-line pattern回復。抽象的次元/Hall条件をいくら追加しても一般単射性は従わない。今回の証明から新規全原予想解決は主張しない。


## 28. 2026-12-03 F-056-grouped — 従属標識の均等群と二段階摂動

**M（制約付き一般数学証明）＋C（厳密有限検算）、Lean P（新規 active module のCI未確認）、元予想O。** [一般証明](F056_GROUPED_TRANSFER.md)、[検証概要](F056_AUDIT.txt)、[Lean](../ResearchVerification/Friedland/GroupedTransfer.lean)。旧台帳を削除せず追記。保存コミット・CIは別途読戻し記録。
- a≥3,b≥p=am,2m≤t≤p,s=a+b−2,T=t−m,g=gcd(T,m),h0=m/g,V=T/g,h=h0 floor(gs/t),L=h/h0,C=b−m−h≥0。正整数weightの和V、V個のbinの重みh0・各label h0回出現、k≤a−1,H=ceil(m/max weight)≤L,Lk−H≥a−2なら **a×b×tのR=a(b−h)項の実接空間全射**。p標識の第2因子は独立座標、第1因子はm>1で従属。幅t全称に適用する十分条件。全1の巡回packing、またはEuclidean complement recursionで構成。eps²のmark swapとepsのdummy transferで実方程式を分離、各行の非零minor積と全行の共通因子選択。F055の独立標識定理を仮定しない。
- 任意の幅partitionで局所R_i≤r,Σp_i≤rなら全域。特に r/c=p/t, p=am≤b,t|cと上記条件で期待ランク達成。非完全充足型(4,14,20;r32)も成立。全k≥1でgrank(4,10k+8,15k+10)=24k+16、F055独立標識の幅partitionは3軸全てで不可能。全m≥2,k≥2でa=2m+2,b=m((2m+1)k−2),c=(2m+1)((m+1)k−2),r=am((m+1)k−2)も成立。既存研究・文献との重複は否定しない。
- 検証: 5050 packing,83285 routing,5205 perfect中1403適用・97は独立幅menu全軸不可（新規解決数でない）。最終12個の元局所Jacobian(GF101/1009)全域、独立56 limit rows・6元局所全域。元全体(4,14,20) rank1120,(4,18,25) rank1800,(5,18,42) 6個630全域→gluing。失敗2回再試行、巨大例の時間切れ・構文修正あり。実行コード・literal係数・ログは会話ZIP。原稿SHA256 f2e24abd0e8635efdbef75b0940f57e492dc4847927c6853b372e005497cc399。
- 新規Leanは二段階摂動・swap・整数budget・complement・4行族の5補題だけ。環境smokeや以前のCIを流用しない。原命題・全局所rank・gluingは未形式化。残課題：不均等群、両因子従属(p>b)、丸め損失、一般非block構成。旧repo提出・PR操作なし。


## 29. 2026-12-03 F-057 — 両因子従属・不均一群・厳密な整数丸め
**M（一般十分条件）＋C（厳密有限検算）、Lean P（補助定理のCI確認待ち）、元予想O。** [証明](F057_DEPENDENT_ROUNDED_TRANSFER.md)、[検証](F057_AUDIT.txt)、[Lean](../ResearchVerification/Friedland/DependentRoundedTransfer.lean)。元問題 Arxiv.0805.3777.isGenericRank_of_le_critical。
- 任意の群サイズm_i、残余係数幅h_i、prep C_i=b-m_i-h_i、p=Σm_i≥t、R=ab−Σh_i。固定点なし置換piと転送d_ij、Σ_j d_ij≤C_i。各行jのh_j個laneに相異なる群のラベルを配分し各laneのΣm_i≥t−m_j、iの使用回数≤d_ij+(pi(i)=jならm_i、他は1)なら実接空間全域。第二因子は全て自由変数とする。個々のraw行で自群yとprepで商を作り、他群yの像を自由に選び、full-spark zでlane消去。非零minor積と二段階摂動で全行同時。**p>a,bも許容。** 任意の全パラメータの配分存在までは未証明。
- F056全weight条件を保持し、b≥pだけ不要と証明。一般weighted構成のzは自由選択。新丸め定理：t=(k+1)m,1≤k≤a−1,p=am,s=a+b−2=(k+1)h+d,0≤d≤k,n=floor(ad/(k+1)); h≥m,kh≥a+m−2,b−m≥h+1_{n>0}なら **R=ab−floor(ps/t)** で全域。n行だけh+1。低行d、高行d−1の余剰、各高行追加k、自己辺禁止、単位容量の全cutを厳密に証明。固定full-spark zで成立。max-flowとlane配分の構成、非零minor積を使用。旧一様hのn点損失を解消。
- 全v≥5で grank_C(7,3v−2,4v+4)=12v−8。v=35u+5の全u≥0で両軸従属が必要な今回の配置、旧独立/F056(p≤b) menuは全軸で不可、最大軸でrも割り切れない。既存他手法・文献との重複を否定しない。丸め例(7,8,8;r22)は既存有限例の別証明構成。
- 検算: 16元局所J全域、126 limit rows（独立再検証全件）、3元J独立再検証、2回再試行。17303丸め参数、94725 cut、324実整数flow。元全体(7,6,22;r28)924、(6,10,21;r36)1260、(9,5,8;r18)360、(8,7,8;r22)448、共通因子で全行階数。初回global seed失敗、巨大cut sweep中断、縮小版完了。5205 perfect形式の旧menu3308→4155（+847、解決数ではない）。証明SHA256 310618e944450c7e3290c59497904322b6e0f5efede21e67e6e55b7c64dab90a、Lean候補 cb40f76f721457cf06237b44c2034eff23ab8d7a09aabd391d25f0e5dc05adda。会話ZIPに完全原稿・実行コード・係数・成功失敗ログ。local Lean/lake127。
- F056 CI 47017559097 は --wfail の警告（GroupedTransfer simp引数、FrontierGapのbinderとtactic focus）で停止。意味を変えない警告修正のみ同時反映。新規Leanは任意線形写像のswap/transfer、span消去、全cut不等式・算術3件、全7補助定理。元命題・max-flow存在・全接空間構成は未形式化。CIは該当SHAで確認する。旧repo正式提出なし。残：任意不均等群への配分存在、一般全域証明、正式Lean。

## 30. 2026-12-03 F-058 — 標識群の個別分割による非零余りの厳密な配分
**M（一般十分条件の紙上証明）＋C（厳密検算）、Lean P（補助6定理、CI確認待ち）、元予想O。** 対象 Arxiv.0805.3777.isGenericRank_of_le_critical。[証明](F058_SPLIT_MARKS.md) commit 7942105359433fb6295d7481591109762bc60a43、[実行記録](F058_AUDIT.txt) commit 24aa670b3920b2331d1f4eb5065ed0025d44ea57、[Lean](../ResearchVerification/Friedland/SplitMarkRouting.lean) commit 1f404396bcf72797c5d020f143ffc197781d030b、active import commit fc83f1e4a29161e180c1ddb57b6f38a0ddec5619。
- F057の二段階摂動を一般化。非predecessor群の各marked yは独立変数なので、群のm_i標識を別々のlaneに配分できる。dummy/predecessorはfull unit。各laneに自群外の異なるt-m_j標識があれば実全射。共通yの非零minor積、eps=0 augmented rankからeps!=0へ。F055に依存しない。
- a>=3,m>=2,m<t<=am,g=gcd(m,t),L=m/g,t/g=(k+1)L+q,0<q<L,k>=1。ell>=g,qell<=a-2,ell(k+q)>=a+g-2,k+q<=a-1,s=ell*t/g,b=s-a+2,h=Lell,b>=m+h なら p=am,R=a(b-h)=ab-ps/t の実marked全射。ell個のL-lane block、q split offsetsを互いに素に取り、predecessorをg full blocks、未使用普通offsetを残full slotsに配置。full k群とsplit q群の各g標識でt-mを厳密に充足。dummy総数 kLell+qell-(a+m-2)=b-m-h。任意指定full-spark z。
- p|R,c=tR/pなら全体の完全充足式と共通因子minor積による全射。特に全偶数a>=4で grank_C(a,3a,(2a-1)(3a-4)/2)=a(3a-4)。Gale normal次元2。F055独立/F056,F057均等群menuは全軸で不可（証明参照）。他の既存証明との重複・文献新規性は未確認。
- 実検算: 22106整数routing、14元局所Jacobian（GF101/1009）、6独立列消去。共通因子の4x12x28 (r32) と5x6x18 (r20) 両素数で全block・元全Jacobian全域。6x18x77 (r84) GF101 全7block 1188、第二素数は時間切れ、全密行列未実施。最初独立消去のiterator実装誤りを修正後再検証。local lean/lake exit127。完全原稿・再現コード・ログ・SHA256 manifestは会話ZIP。新Leanは補助6定理のみ、元全rank証明やofficial checkerは未受理。残: p非倍数、非整数余剰、一般lane割当、全域証明（4x9x22のm3,t11ではk+q>a-1）。


## 2026-12-03 手動 — Plücker多重次数による一般余核の整除定理
**M（一般数学証明）＋C（厳密検算）、Lean P、元予想 O。** [証明](Research/2026-12-03/plucker-divisibility/PROOF.md)、[検証](Research/2026-12-03/plucker-divisibility/AUDIT.md)、[Lean候補](Research/2026-12-03/plucker-divisibility/PluckerDivisibilityArithmetic.lean)。F058までの台帳を開始時に確認、別手法として研究した。
- 任意正整数a,b,c,rのgeneric tangent rank ρ、δ=abc−ρに対し L=lcm(gcd(a,r),gcd(b,r),gcd(c,r)) | δ。原始Plücker多項式、ラベル置換・各因子スケール対称性、SLの中心と可換化を用いた証明。さらにr≥max(a,b,c),δ>0,p=ρ_r−ρ_(r−1)なら正整数α,β,γが a|rα+δ,b|rβ+δ,c|rγ+δ、α≤min(b+c−2,p−1)等、合計≤2pを満たす。必要条件であって一般非欠損性は未証明。
- 任意group size n_hで実座標群余核U=Σmax(0,(a−n_h)_+(b−n_h)_+−(r−n_h))。U<Lなら全域。任意奇数5≤a≤b,r=(a−2)(b−2)+1,c=r/2、および任意4の倍数8≤a≤b,r=(a−2)(b−2),c=r/2で1送信点の実摂動によりUを1または2減らし整除性から全域。13×35×183;r364,U271,L91は合同式からδ91,182を排除。先行研究との重複可能性あり。
- 118624算術形式中U<Lで86、次数条件で追加6の正U例、既知独立性を仮定した条件付き28043。40通常sample、26特殊証明書、26独立dense全階数、26保存係数replay。両素数1009/1013。完全ZIP SHA256 349999ed74ae8f8a28501b89341a915bea8528f1315bf8cfc0d0711d0c22a747。GitHubには要約版数学証明・実行記録・Lean原本、完全原稿/コード/実係数/ログは会話ZIP。local lake127、active CI・公式PR未変更。残: L=1やU≥Lの場合の全排除、幾何部分の形式化。

## 2026-12-03 手動 — consecutive defect filter
[証明・検証](Research/2026-12-03/consecutive-defect/PROOF.md)。前回Plucker整除定理に依存。離散凸性と各項数の整除・座標群上界を組み合わせ、5×14×17の期待rank35を証明。JS 33416形式、168上界改善、1追加零、L=1追加零なし。Lean算術2候補未コンパイル。元予想未解決。

## 2026-12-03 手動 — partial-arm Plücker degree budgets
**M（一般数学証明）＋C（厳密検算）、Lean P、元予想 O。** [証明](Research/2026-12-03/partial-arm-degree/PROOF.md)、[検証](Research/2026-12-03/partial-arm-degree/AUDIT.md)、[Lean候補](Research/2026-12-03/partial-arm-degree/PartialArmDegreeArithmetic.lean)。開始時に89d999cの台帳・出典・VERIFICATIONを確認。前回Plucker原始ベクトル定理に依存、群transferの未形式化条件に依存しない。
- 任意のpartial arm types、x_i=e_g の座標群で厳密余核W=Σmax(0,(b−u_g)_+(c−v_g)_+−A0+w_g)。u_g=C-arm数,v_g=B-arm数,w_g=Aと他armが共存する数,A0=全A-arm数。generic partial corank<=W。互いに素なk_A,k_B,k_C labelsで各一armのみ保持、他fullなら同一原始Plucker次数に k_Aα+k_Bβ+k_Cγ+δ<=W。特にm=qc+t fullと残りC-onlyで(r−m)γ+δ<= (c−t)Q(q)+tQ(q+1),Q(j)=max(0,(a−j)_+(b−j)_+−r+j)。端点のみ検査で全m。
- incidence補強: matrix space dim k、全nonzero rank>=λなら共通bilinear zero locus codim>=min(k,λ)。λ(u,v;s)=min{l:l(u+v−l)>s}。m=r−1>=max dims、marked normals n_AB=λ(a−1,b−1;m−1)等、scalar s_BC=λ(b,c;m)等からq_A=min(max(n_AB,n_AC),s_BC)、cyclic。δ>0なら最後のA-arm増分>=q_A、従ってα<=p−q_A等。r≥cの先行独立性を証明済みと仮定する場合も明示。
- 全一般形式への十分条件: r>c>=s=a+b−2、r(s+c)>=abc、L_r=r、gcd(r,c)=1ならδ=0。δ=rh>0仮定しγ+h>=c、m=c budgetから h<=ab−2r+c−s<=(s−c)(r/c−1)<=0。特に全k>=2,a=2k,b>=a,b≡1 mod 2k(k−1),c=a+b−2,r=kb はperfectかつ全域。a4では全奇数b>=5。文献新規性は未確認。
- Python 34273形式: all-arm+incidenceで304上界改善（L=1で43）、先行独立を仮定すると470追加零（L=1で118）。全m端点で追加1974改善（L=1で157）、320零（L=1で0）。比較は一項数での次数フィルタ、全既存研究との比較・新規解決数でない。16 mixed公式検算、6 preceding rank certificates (7×9×23;r40,7×15×19;r52,5×17×25;r48、L=1、各両素数GF1009/1013)、22独立replay全成功、10000無限族算術。初回時間切れ、改良版完了。ZIP SHA256 2b4ecc1eafd8d285057238d0e9d78b8acbac18cb627092ec0544d7ae24529901。GitHub要約原稿、算術候補、監査概要、統合再現コード; 全原稿/元コード/係数は会話ZIP。local lake127、active CI・公式提出未変更。残: L=1の高rank候補全排除、任意混合配置の最適化、幾何証明の形式化。

## 2026-12-03 F-059 — 混合1/2標識群とsplit-mark方式の一般限界
**M（紙上証明）＋C（厳密検算）、Lean P（補助6定理、CI確認待ち）、元予想O。** 対象 Arxiv.0805.3777.isGenericRank_of_le_critical。[証明](F059_MIXED_MARKS.md) commit bd63f88ebabddf92673b0c02beedbbe4667b7650、[検算](F059_AUDIT.txt) commit 9e509d48c57df0d20e11c659d56032c45ca30cc7、[Lean](../ResearchVerification/Friedland/MixedMarkRouting.lean) commit 732d21a6ab43eb1c9d93256b5aec6c2c4a085eff、active import 0e37e7ba45212e44af2056249e7465f02e19e988。
- F058の正標識群・derangement・lane基準について k=p−t>0,H=Σh_i>s=a+b−2 なら全m_i≤2k、従ってp≤2akが必要。m_i>2kなら各laneで過半の自群markが必要、ordinary targetでfull unitなしは高々1lane、predecessorでは0lane。dummy予算比較でH≤s矛盾。完全予算tH=psでは全incidenceを使うのでh_j≥2、H≥2aも必要。4×9×22;r24の最大軸方向は全幅で(p,t)=(12j,11j),H12。row=4は第一障害、row=9は第二障害。元rank欠損や全orientationの不成立ではない。
- a≥4,0≤v≤a,p=a+v,t=p−1,2≤L≤a−2,(p−3)L≥a,b=tL−a+2。v個m_i=2、残り1（任意順序）、h_j=Σ_{o=2}^{L+1}m_{j−o}（巡回）、H=pL。各laneは選択群のmark1個だけを欠く。ペアは2laneに個別mark分割、singletonは1laneを欠き別laneにmark。d_ij=h_j−m_i（pred）、h_j−2（選択ordinary）、h_j−1（他）。全source予算一致、全lane独立、F058の実二段階摂動でR=ab−pL全域。p|Rならc=tR/pでglobal全域。特に全a≥5で grank_C(a,2a+2,a(2a−3))=(a+1)(2a−3)。文献・他方式との重複は未確認。
- 4233整数配分、独立set検査1181形式151770lane、GF101/1009実局所14行列全域。初期eps1は4回rank40/48で失敗、eps2に修正後成功。共通因子の5×12×35;r42は7ブロック各rank300、元2100×2184 rank2100。local lean/lake127。Leanは算術補助のみ、元命題や幾何形式化は未完。F058 run47024060418のjob build/recheck/audit successを今回確認。F059別SHAの結果を確認する。旧repo提出なし。
- 次：laneでない結合補間を構成すること。一般障害を越えないまま不均等群・整数条件のみ追加しても全称化不能。元予想未解決。

### F059 追加 — 非座標laneの任意結合でも成立する必要条件
[証明・検算](F059_COUPLED_OBSTRUCTION.md) commit 047a7ecfa63188363341134a045e655f307f613b、[補助Lean](../ResearchVerification/Friedland/CoupledMarkBudget.lean) commit 7de72da813b7473decc674ea710d5d813547eb9f、active import aa5fe3982c71fef420bc508212a2ba18f515acde。紙上証明M、補助Lean P。
- F058 augmented eps=0 row limitにおいて任意の非座標yを許す。完全予算tH=ps,k=p−t>0,W=H−s>0。全row full rankならraw capacity等号・全dummy予算消費。Y dim h_j、foreign zの関係空間T dim k。mark lのY部分空間A_lはD_i+K y_l（ordinary）、D_i（pred）。row map ⊕A_l→Y⊗Zが同型なのでY⊗T→⊕Y/A_lも同型。group iへ射影すると(Y/D_i)⊗Tを経由し、ordinary deficit u_ij=h_j−d_ij−1、pred deficit v_i=h_pi(i)−d_i,pi(i)−m_iについて (m_i−k)u_ij≤k、(m_i−k)v_i≤0。source budgetからΣu+v=W。m_i>kならW≤(a−2)floor(k/(m_i−k))、L0=ceil(W/(a−2))として全m_i≤k+floor(k/L0)、p≤a(k+floor(k/L0))≤2ak。h_j≥2も必要。これは任意係数のaugmented limitの障害、eps≠0の実Jacobianの障害ではない。
- GF101/1009 各3seedで全53 incoming dummy triples/field、合計318 quotient matrices。m,k,h=(3,1,3) 最大23/24、(5,2,5) 最大63/65、(4,2,4) 最大40/40。有限検算で全称化はしない。追加Lean 3算術補題、幾何未形式化。次は高次Schur結合の構成または別の大域的方法。公式提出なし。

F059 CI追記：`0e37e7ba45212e44af2056249e7465f02e19e988` の [run 47030481075](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47030481075) completed success、job 143993816989 の pinned/coverage, build/recheck/audit, verified commit 各step成功確認。MixedMarkRoutingの6算術補助定理のみLean検証済み。CoupledMarkBudget追加後の `aa5fe3982c71fef420bc508212a2ba18f515acde` の [run 47031025297](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47031025297) は確認時実行中、追加3補題は未確認。元命題と幾何証明の形式化は未完。

## 2026-12-03 手動 — Plücker次数下界と共有因子の共通核
**M（一般証明）＋C（厳密検算）、Lean P、元予想 O。** [証明](Research/2026-12-03/degree-distance/PROOF.md)、[検証](Research/2026-12-03/degree-distance/AUDIT.md)、[Lean](Research/2026-12-03/degree-distance/DegreeDistanceArithmetic.lean)。開始時95c5a7dの台帳・出典・VERIFICATIONとF059まで確認。前回primitive Plücker/partial-armおよび混合型整除に依存。
- 任意の多項式Plücker代表Pのdegree-distance定理: δ−dim(K(u)∩K(v))≤変更変数block次数和。直線制限で基底graph [I;M(s)],M(0)=0、外部方向kのPlücker minorはs^k可除、終点非零。任意treeの共通核へedge cost和で一般化。Segreの最後の第一因子のみt独立方向に変化させると δ≤(t−1)α+D_A(t)、同様β,γ。t2共通核零ならα≥δ。
- m=r−1、2≤t<a、任意0≤k≤mで D_A(t)≤M(t,b−1,c−1;k,m−k)+M(a−t,b,c;m−k,k+1)。t=aはD_A(a)=M(a,b−1,c−1;m,0)。前段を2ブロックに特殊化し一方の行列stripを商、両local開集合同時成立。mixed coordinate group＋gcd整除で明示上界、従来の次数上界と合同式に下限を追加。
- 1894形式endpoint(t2,a)で1318改善(495 coprime),14零、全tで追加642改善(258 coprime),2零。先行独立を仮定した比較ではendpoint24零(2 coprime)、全t追加11零。新規解決数や全既存手法との比較でない。(4,6,8;r12)はδ12のみ許容、α≥12かつ≤11で矛盾。L=1の(3,11,17;r20),(4,10,23;r27)は先行rank551,910、δ_prev10、β≥δと合同式で全域。先行4、共有因子全域10、GF1009/1013全14独立replay成功。
- 完全ZIP FRIEDLAND_DEGREE_DISTANCE_20261203.zip SHA256 79a1b1ee55427a65043f62532b04466d1a1aa7fc2b5d900fd1448b9cb3c20af6、19 files、CRC/manifest一致。GitHub要約証明・Lean・監査・既存module再利用scan、完全原稿と元コード・実係数・ログは会話ZIP。Lean5算術候補、lake127、active CI・公式提出未変更。全正余核排除未証明。残: 小正余核を排除する共有因子の大域的構造。

## 2026-12-03 手動 — weighted-arm upper-degree exact dominance and barrier
**M（一般数学証明）＋C（厳密検算）、Lean P、元予想 O。** [証明](Research/2026-12-03/weighted-arm/PROOF.md)、[検証](Research/2026-12-03/weighted-arm/AUDIT.md)、[Lean](Research/2026-12-03/weighted-arm/WeightedArmArithmetic.lean)。開始時に1f1cac3の台帳・出典・VERIFICATIONを確認。F059障害、手元mixed-modular/degree-distance原稿と区別。
- 任意非負block重みw、arm cost=他2因子weight和、threshold rank R(t)と原始Pの次数gに Σw g<=∫(rho−R(t))dt。nested基底拡張・多項式倍。全exact重み上限は各blockの最小wedge次数rho−R_iJ（他全点full+当該J arm）の3上限と同値。近似rank証明なら改善余地あり。全single/full型と全座標群サイズを厳密min-plus DPで最適化。pair-selected maskや任意実重みの数値全探索は未実施。
- **一般限界定理**：仮想rho*=N−δ*, S=rd−rho*, g_J+n_J+S<=d なら、rho*以下かつlocal span和以下の任意threshold rank証明からの全非負重み上限は必ず成立。各labelのd個局所cost multiset（n_J−1 arm copies+cheapest radial）、rho*最小costでも各w_iJをd−n_J−S回以上含む。rank>rho*の実証明や次数下限・幾何制約には適用しない。
- **最短軸も無限、L=1の障害族**：k>=2,3∤k,a=4k,mu=2(2k−1)^2+k,D=2mu−1,n=2k−3,c=(2k−1)b+mu,r=(4k−2)b+1,b>=4(mu+a),b=0 mod k,nc+1=0 mod(8k−3)。CRTで無限、rd−N=a−2+mu<d、全gcd=1、critical。仮想δ=1, g=(−r^-1 mod a,b−1,(nc+1)/D)が全caps/合同式充足。全座標方向・全群分けでfull corank>=1（平均群サイズ以下の群でQ>0）。ゆえ全coordinate weighted upper degree testでもδ=1を排除不能。実際のδが1という主張でない。他のrank・lower-degree法を否定しない。
- 実行：476形式4259候補、42排除（19形式改善、L1で14、追加零0）、全42独立再構成は別軸への単一singleton型、20 tiny全列挙一致。条件付き842形式2337候補追加改善0。18実partial Jacobian証明書GF1009/1013、18独立replay、10020族算術（167最短軸）、800重み検算。ZIP SHA256 7dfa6a2a420d063c210a2bcd14a75af454c2835ace69745073d58ee07c8c6b16。GitHubは要約証明・Lean原本・監査・算術コード、全原稿/DP/係数/ログは会話ZIP。local lake127、6算術候補未コンパイル、active CI・公式提出未変更。残：上側次数予算以外の構造、実接空間の大域構成。

## 2026-12-03 F-060 — dependent marked-column growth without routing
**M（一般成長定理の紙上証明）＋C（厳密検算）、Lean P（3補助定理のCI未確認）、元予想O。** [証明](F060_COLUMN_GROWTH.md) commit 3d04c7195ab8aeaabd50f40474ff37bf438a1cc6、[検算](F060_AUDIT.txt) commit 6a304c7110c6a26f6fb175cc46b01af4d9c476aa、[Lean](../ResearchVerification/Friedland/MarkedColumnGrowth.lean) commit 02d4c5ec82f0b8da8965b641d0d05951c4521f88、active import 2d1c310703d6faa492f2066d09e8676425078951。対象 Arxiv.0805.3777.isGenericRank_of_le_critical。
- t>=2,p=t+k,1<=k<=a-2、任意指定full-spark z_1..z_pについて、p marked とR-p zero-z dummyの実接空間全域 L(a,b,t,p,R) => L(a,b+t,t,p,R+at-p)。p>a,bも許容し、余剰とR=ab-floor(p(a+b-2)/t)を保存。任意反復、k<=b-2なら転置可。全seed存在やk>=a-1の場合は未証明。
- 新ブロックU dim t。ell_i in A*, v_i in U* を(k+2)-spark/t-sparkに選びW=span(ell_i tensor v_i), dim p。各I size k+1、y_I annihilate v outside I、x annihilate ell_I のrank-one x⊗y_IがW^perpを生成することを証明。v basis、extra E size kでI=E+jからF=Σlambda_j ell_j⊗v_j+Σell_e⊗w_e、I=E-e+{1,j}からw_e|ker v_e=0、従ってF in W。at-p independent dummy pairs選択可。marked x_jはcyclic k個のellのみ消去。dual H=Σell_i⊗v_i⊗f_i、各rowのactive t v_i独立でf_i(z_j)=0、各labelのactive t z_j独立でH=0。旧block/newblockの非零minor積で共通xを選ぶ。F059 limit/routingを使用しない。
- GF1009 actual seed (4,9,11,p12,R24) rank396、extended (4,20,11,R56) rank880、独立scalar matrix/row elimination両成功。10 growth块 (k<=6) のdummy spanとpt square全rank。seed初回係数不適合を棄却、2回目成功。任意n>=0で grank_C(4,9+33n,22+88n)=24+96n：3回ずつ成長、R/p block gluing、perfect equality・critical gap2+11n。既存別方式・文献との重複は未確認。F059のlimit障害への反例ではない。完全原稿/係数/再現code/log/SHA256は会話ZIP。
- F059追加CoupledMarkBudgetのrun47031025297 job143995671218 completed success、pinned/coverage、build/recheck/audit、report verified commit各成功を今回確認。3算術補助のみ。F060 run47038108041は確認時in_progress、3補助定理未検証。local lean/lake127。幾何rank-one補題、共通係数gluing、全seed・原命題はLean未形式化。旧repo・公式提出操作なし。次：rank-one補空間の構成をk>=a-1または幅<tの成長へ拡張し、seedを一様に解く。

F060 追加：p=d*t+k,d>=1,0<=k<t のとき k=0,d<=a または 1<=k<=a-d-1 なら同じ成長定理。d-1個の1次元summandにt marksずつ、残余dim a-d+1にt+k構成。全dummy数at-p。k=0は座標ブロック直接。証明追記commit33445c2c9a491a8dd4d2e5344a997d79b4aa784d。GF1009実new-block 4例 (a,t,p)=(4,3,7),(6,5,12),(6,7,23),(8,8,28) rank36,150,294,512全域。非零余りk>=a-dと全seedは残存。新規Lean主張なし。

## 2026-12-03 手動 — 双対・既約分母による長方形成長（F060拡張）
**M（紙上一般定理）＋C（実行済み有限体証明書）、Lean P（算術候補3件、未コンパイル）、元予想 O。** [証明](Research/2026-12-03/dual-rectangular-growth/PROOF.md) blob 9307b82ed0f71195ae381cbe128502e4b1812514、[再現コード](Research/2026-12-03/dual-rectangular-growth/verify.py) blob 330f32c1ae8c748a354586049fd932a17a4f268b、[実行ログ](Research/2026-12-03/dual-rectangular-growth/audit.log) blob e49144b503ca631f2754700cc586b2f1100d85c0、[Lean候補](Research/2026-12-03/dual-rectangular-growth/DualRectangularArithmetic.lean) blob 2cdc83d9d54023d1ce96b2d25e853e8d4dde1c48。開始時の台帳 9876201ba33988977de6ce4bae3914e6b7271aa6、出典・VERIFICATION・F060本文・先行記録を照合。
- 二腕の正方新規ブロックに標識・ダミー交換対称性 G(a,t,t,p)⇔G(a,t,t,at−p) を導入。g=gcd(p,t),v=t/g,m=p/g=dv+k, t≤p≤(a−1)t について k=0 または k≤a−d−1 または v−k≤d（特に v≤a なら全中間標識数）で、任意h≥1の長方形新規ブロックが全域。L(a,b,t,p,R)⇒L(a,b+hv,t,p,R+h(av−m))。既約分母vは厳密予算上の最小正増加幅。全局所余剰保存。共通変数の非零minor積による全ブロック結合。Lは存在命題であり、任意指定full-spark zに対する拡張ではない。二腕限定の必要条件p≥t,q≥uも証明。
- seed (5,12,5,14,18) の実300×328微分行列はGF1009/1013でrank300、独立転置小行列式697/44。任意i,n≥0で grank_C(5+5i,42+70n,30+70i+55n+125in)=84+196i+154n+350in。第一/第二軸の反復成長と第三軸の共通minor積で証明。全軸無限にでき、criticalかつperfect。既存文献や他研究との重複未調査。
- 両素数7二腕＋4実局所行列ずつ、全22証明書成功。401540既約分母範囲の算術条件（うち89848は旧既約正方条件でなく双対条件を必要とする；原予想新規解決数ではない）、10201族恒等式検算。NumPy2.3.5整数演算、別転置行列式計算。コードとログのローカルgit blob一致。F060 run47038108041とF059追加run47031025297 completed success を確認、先行算術補助のみ。local lean/lakeなし、新候補はactive importせず、公式提出未変更。
- 残：v>aかつa−d≤k<v−dの一般新規ブロック構成、全seed存在、任意の大域丸め予算・元命題のLean幾何形式化。元Friedland予想未解決。

## 2026-12-03 F-061 — balanced Fourier cycles

**M (general paper proof) + C (executed exact certificates), Lean P (five auxiliary lemmas pending CI), original conjecture O.** Target Arxiv.0805.3777.isGenericRank_of_le_critical. [Proof](F061_BALANCED_TWO_ARM.md) commit 1c6fbf14cacebff50bb53bd102924d61f8bb012b blob 1f56f4ca6e6805eadce00a0e96798e781dbe65a5, [audit](F061_AUDIT.txt) commit d1aa96ab187054fcb3ea9d6b2ff42d528b64c529, [Lean](../ResearchVerification/Friedland/BalancedFourierCycle.lean) commit 81d4766b5920d1e592d2693fca6bad4f00144b40 blob bb966912c791ea325af3cf3acc9cce0cc7977282, active import commit ba682a258d08d781d6409155f6a71a03b62be148. Start ledger blob 253f6059cd12291e6925430189c739166b46c0ae; verified source and workflow; F060 and manual dual-rectangular-growth consulted.
- Exact generic rank of two-arm T: U^p + Z^q -> A tensor U tensor Z for all positive a,u,t, nonnegative p,q. If p<=t: D=min(q,au), rank=tD+p min(u,au-D); if q<=u symmetric; if p>=t,q>=u rank=min(aut,pu+qt). Independent generic z and quotient projection prove first case. General middle case from a=3: p=t+k,q=u+l. Base marked x_j=(lambda_j,lambda_j,1), dummy X_i=(3mu_i,2mu_i,1), z,y coordinate; roots of unity. Dual residual is scalar times cross product, Fourier moments on torus. Extra marked/dummy equations on edges (i,j)->(i-1,j+1) with multipliers 2,3. Balanced words of densities k/t and 1-l/u give interval discrepancy one-sided <=1. Superabundant: each gap-delimited path contains double and vanishes; gapless cycle product >1 or double. Subabundant: each path has at most one double, all equations independent. Line summands extend a>=3; a<=2 trivial middle. No previous flow/normal-space theorem needed.
- All exact rectangular growth: t<=p<=(a-1)t, any u>=1, L(a,b,t,p,R)=>L(a,b+u,t,p,R+au-floor(pu/t)). Exact budget preserved for u=t/gcd(p,t), all remainders and denominators. Existential z, not arbitrary prescribed z; rounded widths may lose 1. Sorted critical expected ratio always c<=r<=(a-1)c. Fixed reduced ratio rho=p/t now finite seed box a,b<=ceil(rho)+p+ceil(rho^2)+t+1 via exact growth, conditional on every relevant seed. Uniform seed theorem across unbounded ratios still open.
- New demonstration (not novelty claim): all i,n>=0 grank_C(4+14i,5+35n,7+35i+63n+343in)=10+50i+90n+490in. Ratio 10/7 outside old a=4 growth condition. Seed 4x5x7;r10 actual rank140 at both GF1009/1013, 14i/35n exact growth, common polynomial minor gluing and perfect lower bound. All axes unbounded.
- Executed 23104 graph cases, 17 actual two-arm matrices, 15 independent scalar reconstructions/eliminations, 51 preliminary random matrices, 2 seed primes and 10201 family arithmetic checks. Local full proof/coefficients/code/log/manifest in conversation ZIP. Local lean/lake/elan absent. New module contains interval bound, doubled edge, chain product, cycle vanishing, exact budget only; geometric theorem and full seed theorem not formalized. Official checker/old repo untouched. Next: uniform marked seed existence; exploit new unrestricted two-arm ranks in inductive splitting. Original conjecture remains open.

## 2026-12-03 手動 — Euclidean pole induction：全二腕部分接空間の一般階数を確定
**M（全称数学証明）＋C（厳密検算）、Lean P（幾何未形式化）、元予想 O。** [証明全文](Research/2026-12-03/euclidean-pole-two-arm/PROOF.md) blob e249b4d6b61bbc4c41a98f6369772bf65d2f34ca, [再現コード](Research/2026-12-03/euclidean-pole-two-arm/rounded.py) blob a037274fcb884141a3e9c5825ebb533d2f936b6d, [補助](Research/2026-12-03/euclidean-pole-two-arm/verify.py) blob 9d51aad8750fcea79ce82ee135fd86971673a2ed, [実行監査](Research/2026-12-03/euclidean-pole-two-arm/AUDIT.md) blob 33925530f52e0c2ddf763414c299210a55bef47e。開始台帳 253f6059cd12291e6925430189c739166b46c0ae。F060と双対成長の残る分母制約を全撤廃、F060のrank-one complement仮定に依存しない。
- 任意a,U,T>=1,p,q>=0、二腕 span S=Σ x_j⊗U⊗z_j + Σ x'_i⊗y_i⊗Z。P=min(p,aT),Q=min(q,aU)。a=1ならrho=UP+TQ-PQ。a>=2,P<Tならrho=TQ+P min(U,aU-Q)、Q<Uならrho=UP+Q min(T,aT-P)。P>=T,Q>=Uなら **rho=min(aUT,UP+TQ)**。全中間標識数・全長方形・全整数丸め（injective/surjective両方）の一般証明。二腕の定理であって全三腕予想の証明ではない。
- a=3でU=m+n,T=k+l,p=l+2k,q=n+2m。低低自由係数nl、高高互換式mk。元双対核≅ker K、K_{ij,αβ}=B_{iα}C_{jβ}[-xα yα(vj−sβ)/(vj−xα)+τβ sβ(ui−yα)/(ui−τβ)]。同方向サイズは矩形単位行列、m>n,l>kなら旧(m−n,k,n,l−k)にn×kの極ブロック、m<n,l<kなら旧(m,k−l,n−m,l)にm×lの極ブロックを追加。eta行scaleで非零三角minor、全次元の最大階数を帰納証明。D=ml+kn,N=min(mk,nl),M=N(D+2)+D+nl+2n+2l+1 とすると各stepの非零整数eta≤M+1で選択可能。a>3は3次元coreと標識/ダミー1次元の直和。小p/q領域も厳密に証明。
- L(a,b,T,p,R)（存在命題）でT≤p≤(a−1)Tなら **任意U≥1で L(a,b+U,T,p,R+aU−floor(pU/T))**。既約分母による制約なし、任意幅増加可。旧余剰S=TR+p(a+b−2)−abT、新S'=S+(pU mod T)。最適seedの余剰0なら任意幅で厳密最適、一般最適seedから1回の任意幅増加は最適+高々1点。丸めの繰上がりの全三腕解消は未証明。GF1009/1013 seed L(4,5,7,10,10) rank140、従来のa=4,v=7,k=3条件外。任意i,j>=0の grank_C(4+14i,5+70j,7+35i+126j+686ij)=10+50i+180j+980ij、exact growthと共通minor積、critical/perfect。既存文献や他手法との重複未調査。
- 実行GF1009/1013: 450正方縮約、8192不等幅縮約、26元正方/厳密長方形、38元丸め行列、10意図的特異行列の元対縮約余核一致、1180全count regime、12元局所微分。全指定検査成功。Cauchy一項特殊化の欠損例は棄却、全二腕の反例ではない。完全実行コード/ログ/ハッシュZIP FRIEDLAND_EUCLIDEAN_POLE_20261203.zip SHA256 14ac07bd5382954f49ed5ee91ef0690cc52ba49e7849e8687e022de763fe3fbe、CRC/manifest照合。repo再現コードは不等幅と全count実行部、補助は元verifyから抽出。local lean/lakeなし、公式PR・active CI未変更。
- 残る本質：全最適基底Lの存在、任意global予算とshared-mark gluing、全幾何Lean形式化。今回で成長ブロックの一般存在問題は閉じたが、元Friedland予想は未解決。有限検算や新規無限族の件数を全予想解決率としない。

**並行研究照合追記**：開始時の台帳は同じ blob 253f6059 であったが、終了時に F061 balanced Fourier cycles が先に追記されていたことを確認し、[F061本文](F061_BALANCED_TWO_ARM.md) blob 1f56f4ca6e6805eadce00a0e96798e781dbe65a5 を読んだ。結論は同じ二腕一般階数・任意幅成長で、今回のEuclidean poleは独立した別構成（有理数/整数係数、各stepの明示的非零eta上界）である。一般階数の被覆範囲や無限族をF061と二重計上しない。F061のCI [47046665478](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47046665478) は確認時in_progress、幾何未形式化。次の主課題は両証明共通の最適seed存在。

F061 final read-back and CI status: Additional full rank formula audit 240 cases, one finite-field coefficient retry, 16 independent transpose checks, all matched; audit update commit c97857f7018461d1ef718e1acc2368d8b9d77b18 blob 0ae311f49fe889924a4874810ffb58bcb0639638. Active import ba682a258d08d781d6409155f6a71a03b62be148 [run 47046665478](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47046665478), job 144048039353: pinned versions/coverage success, build/kernel recheck/axiom audit in progress, so new five lemmas remain P. Local Lean blob matched remote bb966912c791ea325af3cf3acc9cce0cc7977282; proof and audit read-back exact to uploaded content (remote proof condensed relative to full local manuscript). No official acceptance.

## 2026-12-03 手動 — exact pencil seed ranks / coprime perfect reduction
**M（一般数学証明）＋C（実行済み厳密検算）、Lean P（今回の幾何未形式化）、元予想 O。** [証明](Research/2026-12-03/pencil-seed-rank/PROOF.md) commit 0c0c2592c43807e0c3faa56ee90444d8776816e9, blob 91b1c10c12aea3769eaf8227f7448ac3e47615b2、[検証](Research/2026-12-03/pencil-seed-rank/verify.py) blob 29775159b62378e8b629f76e8ee6548b49b91042、[大域検証](Research/2026-12-03/pencil-seed-rank/global_verify.py) blob 7c7ca0cb4211020655464eabc55c6a6c12ccb20f、[ログ](Research/2026-12-03/pencil-seed-rank/audit.log) blob 32fa7f1e52722eafc8a2c6a79a4b050e24d0084e、[大域ログ](Research/2026-12-03/pencil-seed-rank/global_audit.log) blob acb245ac64ae96d16c4e882eb4e19fcb53075777。全4実行ファイルのlocal git blobとremote一致。開始台帳 000769d16e8f147332d4ca13dcf444ea0617996f、出典・運用規則照合。F061/Euclidean poleの二腕定理に依存、F034/F040との重複を明記。
- 任意a,t>=2,b>=1、p>=m0=(a-1)(t-1)+1、q>=0のmarked p/dummy qについて、d=(at-p)_+,u=(b-p)_+とすると **generic corank delta=[du-min(t,d)q]_+**。b>=pでは独立marked yで各marked column normalを消去し、残部に全二腕階数定理。b<pではb=pのfull witnessを射影。F040の過剰標識公式を任意a,tおよびb<pに拡張。b>=p,p<m0,q=0ではdelta=p(m0-p)+(b-p)(at-p)_+、q>0のnormal結合は未解決。
- **全幅2の厳密公式**（2<=a<=b）: p=0なら2[ab-q]_+、p=1なら[(a-1)(b-1)-q]_++[ab-1-q]_+、2<=p<=aなら[2ab-p(a+b)-2q]_+、a<=p<=bなら[(2a-p)_+(b-p)-min(2,(2a-p)_+)q]_+、p>=bなら0。独立marked領域は座標化、異なるzに対応する1次元残余を2つずつ組にして実rank-one dummyを構成、奇数pでは交互labelのleftoversを消去。全prefixに対する最大階数を証明。過剰領域は前記定理。
- 完全次元critical r(a+b+c-2)=abcで偶数軸wを幅2の互いに素なblockへ分ける方式の**必要十分条件**: w|2r, 2<=p=2r/w<=min(他2軸)。局所予算の和は等号なので全p_i=pが必要。p>x=min(他2軸)なら正確な余核下界p(p-x)>0でこの方式は不可能。一般配置・予想の反例ではない。gcd(r,c)=1ならc|a+b-2、0<a+b-2<2cよりc=a+b-2、r=ab/2、a,bの偶数軸で上の条件成立。従って全coprime perfect critical形式（さらに全c=a+b-2,ab偶数）が成立。F034既存十分条件との重複があり新規解決数には数えない。非perfect coprimeは未解決。
- GF1009/1013、NumPy2.3.5整数演算で414明示prefix、448任意幅2、874任意幅過剰標識、10元全Jacobian、全1,746検証成功。元全体1件はseed0で局所判定不合格、seed1成功。1691 middle-plane算術。a=3..20,b=a..50,critical cのperfect 5559（既知例外除く）、偶数軸9730件の方式必要十分条件検算、1576形式で方式成立、全237 coprime perfect成立。有限標本の方式被覆であり全予想解決率ではない。ローカルlean/lakeなし、今回の形式化・公式提出・active importなし。先行F061 [run 47046665478](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47046665478) completed/successを再確認（5補助定理のみ、幾何未形式化）。
- 残: p<m0で一方のmarked因子が従属する一般幅のseed、非perfectの丸め・重複標識による大域結合、幾何Lean形式化。幅2の正確な判定は得たが元Friedland予想未解決。

## 2026-12-03 手動 — normal-line boundary：全外部幅・従属標識の厳密階数
**M（一般数学証明＋有限基底証明書）＋C（厳密実行検算）、Lean P（幾何未形式化）、元予想 O。** [証明](Research/2026-12-03/normal-line-boundary/PROOF.md) commit 0b2c9c4ea2de8fac6f2b5588061c4461e6757f3e, blob 57eecc2f730534fca99e657b4099f98f3d07a422、[整数係数](Research/2026-12-03/normal-line-boundary/SEEDS.json) blob 0b836dab01e9c8dd7a32ebe945d33a43966e9e1b、[独立再現コード](Research/2026-12-03/normal-line-boundary/replay.py) blob 597bc79372c3cb405e1c0d19696924b6e8d284d9、[監査](Research/2026-12-03/normal-line-boundary/AUDIT.md) blob 455f1c9322337254fb84aa99aa115214630e5c36。開始台帳78b21427c53d63a7af67437febf7fa1701bc5944、F061/Euclidean pole二腕定理に依存。旧F044本文の新repo取得は404であったため法線全生成は独立構成。
- 任意a>=3,t>=2,b>=1,p=(a-1)(t-1),q>=0,d=a+t-1。t>=3,(a,t)!=(3,3)、またはt=2,b>=pならgeneric corank **[p+d(b-p)-tq]_+**。t=2,b<pは法線spanが2次元なので **[2b-p-2q]_+**（旧pencil公式と一致）。(a,t)=(3,3),u=b-4なら全bで **max(0,4+5u-3q,4+3u-2q)**。t>=3の期待式からの例外は(a,b,t;p,q)=(3,3,3;4,0),(3,4,3;4,1),(3,5,3;4,3)のみ。途中のt=2,b<pを含む無条件期待式は誤りと確認し、最終証明・コードでは訂正済み。
- 各N_iは1次元。格子の第一行を摂動し、s=t-1, w_k=k, Delta_k=w_k-w_(k-1) (cyclic), ΣDelta_k B_k=0。A^0差をDelta_k B_kとするとW_jk=(A_k-A_j-(w_k-w_j)B_j)/(A_k-A_j-(w_k-w_j)B_k)はA=A^0+eta wで巡回置換位置だけ単純極。eta Wの非零monomial極限から任意t個の評価のgeneric独立。Bの自由係数1..3s(s-1)/2+1、eta<=2s(s-1)+2の明示探索上界。b>=pは二腕の外部余りr2と法線余りr1を同一実rank-one dummyで結合し全prefix最適。b<pはC^pからBへの射影でk=p-b個の関係式、法線spanと評価独立の群配分でmin(p,kd+qt)階数（例外では正確なspan次元を使用）。
- a,t>=3の非例外法線spanは全V（d次元）。不等幅はrow-zeroの極行列＋column-zero quotient、正方m>=5は1標識のz摂動と4-cell cycleの非零微分、m=4のみliteral整数基底GF1009/1013。例外3×3は4射影frameで全N_i alternating、span3/eval2、対称部分2uから上界2q+min(q,2u)。u=0..4 literal prefix基底、u→u+3,q→q+5の二腕成長で全称化。旧F044・pencilとの重複を新規解決数に数えない。
- 大域結果：全奇数a>=3,L>=2でc=(a+1)L,b=(a-1)(a-2+c)/2,r=a(a-1)L、grank_C(a,b,c)=r、critical/perfect。幅a+1のL個block、各p=a(a-1) marksとq=r-p dummies、共通minor積。既存文献との重複未確定。例(3,8,9;r12),(5,12,30;r40)。
- NumPy2.3.5/Numba0.65.1、両素数62 pole/grid、104 mixed構成・660 prefix・310元微分、4大域元行列、62 exceptional literal prefixと2 square4 normal spanを独立original/transpose消去で検証、62 span構成、262射影後元微分（t=2訂正後の拡張suite）。初回大規模検算時間切れは保留、最適化・当該例除外後の宣言suiteは全成功。literal standalone replayも成功しSEEDS.json/replay.pyのlocal git blobとremote一致。ローカルコード・ログZIP FRIEDLAND_NORMAL_LINE_BOUNDARY_20261203.zip SHA256 2b36e98e16b5df3181234f611c4f36a84cb9e130fe59ec46d7bd1e6ac0c67052、16 entries CRC確認。Lean/lakeなし、新規幾何のカーネル受理・公式提出なし。
- 残：法線次元>=2となるp<(a-1)(t-1)の一般従属標識、任意global予算と重複標識、全Lean接続。元Friedland予想未解決。

## 2026-12-03 F-062 — under-marked Cauchy normal batches

**M (general auxiliary paper theorem) + C (executed exact certificates), Lean P (five new algebraic lemmas pending CI), original conjecture O.** Target Arxiv.0805.3777.isGenericRank_of_le_critical. [Proof](F062_NORMAL_BATCH.md) commit ef26555880dc436bbccb712f38b8781c956cb085 blob 7bbc1823e22387c3f90eb325c75cd7dd86f9eea7, [audit](F062_AUDIT.txt) commit f0d11d802fb20124c73dbb248640118836388216 blob bd93739c5972127da7675bc0c122dd6c3ff6c74c, [Lean](../ResearchVerification/Friedland/NormalBatch.lean) commit 725d603730477f45a3e2148385dee24e20b4bf4f blob 5ef73150411b92b4ad77424b8c2dcdfa1576cb03, active import commit 4a63f2f81cafa08881ee82eccac4ac2038e10a32. Start ledger blob 78b21427c53d63a7af67437febf7fa1701bc5944, source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e; verified source/workflow and F061; concurrent pencil-seed-rank proof checked. The latter treats p>=m0=(a-1)(t-1)+1; this result is below it. Other historical work may overlap.
- For a>=3,t>=2,1<=h<t,p=(a-1)(t-1)+1-h,b=p, p marked full tangents plus q dummy third arms, generic corank delta satisfies max(0,hp-tq)<=delta<=h max(0,p-mq), m=floor(t/h) except m=2 at (a,t,h)=(3,3,1). If h|t, outside exception, **delta=max(0,hp-tq)** all q. In particular dimension-optimal q=ceil(hp/t) works, with unbounded a,t,h. Exceptional a=t=3,p=b=4,h=1: exact delta=max(0,4-2q) by alternating normal matrices of simultaneous projective frames; q=1 actual rank34/36 instead of expected35. Not a counterexample to full conjecture.
- Proof: independent marked y columns, h-dimensional N_i; injective sum of evaluations at common x_0 for any <=m labels, established by nonzero minors of augmented normal equations. Background rank-one marks on a-2 rows, t distinguished pairs x_j=w_j e_0+v_j e_{a-2}+e_{a-1}, z_j basis, normal evaluation D_(i,k),j=K_ij(u_jk-u_ik), K_ij=(v_i w_j-v_j w_i)/(v_j-v_i). Even batches or spare slot: scaled Cauchy triangular blocks. Odd exact quotient h>=2: corank-one layer-2 perturbation, Cauchy pole choice makes left kernel pair nonzero. h=1,t odd>=5: perturb one background x, skew-kernel derivative n_s*kappa_s*sum n !=0. t=3,a=4 rational base det -371/2600, extend to a>=4 by extra rows killed by beta. Finite product of nonzero minors with shared x_0, disjoint dummy y supports. No assertion of arbitrary overlapping normal-map additivity.
- For b>=p, d=at-p=a+t-2+h,u=b-p, full with q=ceil(p/m)+ceil(du/t), using F061 two-arm theorem on unmarked columns. In divisible nonexceptional regime this is dimension-optimal or +1; exact if hp or du divisible by t or nonzero residues sum>t. F061 exact-period growth extends such seeds. Remaining shared final dummy rounding and p<m0-(t-1), b<p, other ratios. 
- Actual GF1009/1013 integer audit: 336 specialized normal systems, 250 generic batch systems, 34 original Jacobians, 1 retry; 54 odd-quotient repaired systems, 18 odd-line perturbations; 24 independent direct-index Jacobians/column elimination; all passed. Rational 4x3 factor base and exceptional frame checked with exact rationals. Full proof/coefficients/reproducible code/logs/manifest local conversation ZIP; remote proof is condensed. Local lake exit127. F061 run47046665478 completed success (build/kernel recheck/axiom audit; only five algebraic lemmas). F062 [run47054959407](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47054959407) job144075940910 in_progress at check, pinned coverage passed, build/kernel/axiom audit in progress. No official checker, no geometry Lean proof, no original-repo operations. Original conjecture open.

F062 final supplement: [updated proof](F062_NORMAL_BATCH.md) commit 79b18052f583ea6c760c7550a9154a83776026ab blob 6416ad8ebc75914b93b8e3a8400b2e0bbf138bc2, [updated audit](F062_AUDIT.txt) commit 9ac20d074f890410e60dbfc1b4371a9be0b5d02a blob c5fb730abf422cd39b850b3ebd1d621aed1cf901. For nonexceptional h|t base a0,t,h,p as above, v=t/gcd(p,t), a=a0+i*v,b=p+j*v (i,j>=0), c=t*g,r=p*g,g>=1, if r equals expected rank then grank_C(a,b,c)=r by F061 exact-period growth, optimal local padding, common-minor gluing and lower bound. This is a uniform sufficient criterion, not all forms. Example (4,31,18;r44) verified actual shared x,y across all two 1116x1166 blocks at GF1009 and GF1013: four rank1116 matrices, not a dense global elimination. Other examples arithmetic only; no novelty claim.
CI correction: initial run47054959407 failed --wfail on NormalBatch.lean line20 unnecessary tactic combinator (five #print axioms output allowed but full kernel/audit skipped). Changed only '<;> ring' to '; ring' in commit 2f6e851694cc399a0a1f8799c2d5ad9d84cec629, final Lean blob 0bea4d7eac4293cd9de5f8615806d3de5619a0fb verified matching local. [corrected run47055378595](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47055378595) job144077283957 still in_progress at final check, pinned coverage passed. Status P until successful completion. Full geometry and official checker remain unverified.

Final CI read-back: corrected run47055378595, job144077283957 completed SUCCESS. Job log: build completed successfully (8726 jobs); leanchecker explicitly checked root ResearchVerification; axiom-audit audited 109 declarations under ResearchVerification, all within [propext, Classical.choice, Quot.sound]; Verified commit: 2f6e851694cc399a0a1f8799c2d5ad9d84cec629. New five algebraic lemmas verified at this commit, not the geometric theorem or official submission. Initial failure preserved in history.

## 2026-12-03 手動 — normal restriction / exact hyperplane bands
**M（一般数学証明）＋C（実行済み厳密検算）、Lean P（今回の4算術候補は未コンパイル）、元予想 O。** [証明全文](Research/2026-12-03/normal-restriction/PROOF.md) blob 23e1d2b01cc3d0f77e35ac6c940292ed0c7a555d、[実行コード](Research/2026-12-03/normal-restriction/verify.py) blob c4acc80fdb41460b22896d6ea91f5f4847b73cab、[実行ログ](Research/2026-12-03/normal-restriction/audit.log) blob fd427ab3b06a9baae67216141ccccb6b23924655、[Lean算術候補](Research/2026-12-03/normal-restriction/NormalRestrictionBudget.lean) blob 6fcf5de62a3d97613076051fafe8b05fe4d41d7e。全4ファイルのlocal git blobとremote一致。開始台帳4d78fb30c73c478f552dbd6f4e732ecca3d18c88、出典・運用規則確認。F061/Euclidean pole二腕階数定理、h'=1の応用のみ前回normal-line境界に依存。
- a>=3,t>=2,t<=p<=(a-1)(t-1),b>=p、h=(a-1)(t-1)+1-p,d=at-p,u=b-p,D=ph+du。s>=1,s(t-1)<=h の任意s次元Wへの制限は、N_i→W*⊗z_i^perp、V→W*⊗Z*が全射、核は(a-s,b,t;p,0)の元双対核。D_W=s(tb-p),D'=D-D_W、h'=h-s(t-1)。二腕定理よりq<=floor(D_W/t)ではdelta=D-tq、Q=ceil(D_W/t),q>=Qでは [D-tq]_+<=delta(a,b,t;p,q)<=delta(a-s,b,t;p,q-Q)。s=floor(h/(t-1))で残法線h'<=t-2。Q個の実rank-one dummyで制限を消去し、縮約後のdummyをlift。h'=0,1の通常期待式が成立する場合は最小全射予算との差高々1、t|D_Wなら全prefix厳密。3×3法線例外は先行式で別処理。h'が全称的に解決されたとはしない。
- **h=s(t-1)任意s**：純marked列の制限が同型となるので二腕定理でD_N=ph、外部二腕D_E=duの各消去は全prefix最適。t|D_N または t|D_Eなら両者の順序選択で全qの正確なdelta=[D-tq]_+（b=p含む）。常にceil(D_N/t)+ceil(D_E/t)で全射（最適+高々1）、和が最適ceilと一致する場合は全射予算のみ最適。両非零余りの一般的結合は未証明。
- **h=t-1,p=(a-2)(t-1)+1**：任意a>=3,t>=2,b>=p,q>=0で **delta=[p(t-1)+(at-p)(b-p)-tq]_+**。共通X*のnormal evalは超平面z_i^perpと同型。p=kt+m、t個のlabel群の等式を実dummy (X*,e_i-e_j)で課し1点あたり厳密t次元消去。残m labelsは外部余核r_E次元へのz_i制限がmax rankとなるよう選ぶ（全z_iがZを張ることとfull spark）。normal remainderと外部remainderの和の次元min(t,r_N+r_E)。同一X*と混合Yで両者を結合し必要なら最後に純marked dummy。全端数・全prefix厳密、有限検算の外挿ではない。
- 大域応用：a=4+3m,k=1+3n (m,n>=0), t=a,L=1+k(a-1),p=(a-2)(a-1)+1,b=p(2+ak)/3,c=aL,r=pL。完全次元かつsorted critical、幅aのLブロックの共通minor積よりgrank_C(a,b,c)=r。例(4,14,16;r28),(7,49,93;r217),(10,100,292;r730),(13,169,665;r1729)。全軸無界、既存文献や過去成果との重複は未調査。
- 実行 NumPy2.3.5・Numba GF1009/1013：246縮約setup・922縮約前後rank比較・384元Jacobian、88一層setup・994全prefix・350元Jacobian（46両余り・8二段余り）、64複数層setup・40整除setup・732prefix・64元Jacobian、6大域元Jacobian全域、2600族恒等式。初回runner起動失敗、直接実行で有限体初期係数に特異1例、次元を検査して再選択し最終suite全成功（retryログ保存）。元の全Jacobian計804。ZIP FRIEDLAND_NORMAL_RESTRICTION_20261203.zip SHA256 07e67b894e45a7337e1a733cebeb2adf1d056ca04f537eca4b0e1b275e9416a4、7 entries、CRC/manifest一致。今回はLean候補を研究archiveのみに保存、active import/公式提出なし。
- 並行F062の更新を終了時確認： [F062_NORMAL_BATCH.md](F062_NORMAL_BATCH.md) blob 6416ad8ebc75914b93b8e3a8400b2e0bbf138bc2。1<=h<tのCauchy batch方式とは異なる制限写像。新しい縮約と組み合わせると b=p,h'=ell>=2,ell|t でF062の最適小次元seedを利用可能。t|D_Wなら全prefix最適、それ以外でも最小全射予算との差高々1。これは双方の紙上定理からの系であり独立の検算済み定理として二重計上しない。F062の台帳上の修正CI47055378595 completed SUCCESSは5代数補助のみ。
- 残：h'∈[2,t-2]の一般非整除seed、s>=2の両余り結合、b<pの両軸従属、任意global結合・幾何Lean。元Friedland予想未解決。

## 2026-12-03 — exact carry for arbitrary multiple hyperplane bands
**M (paper theorem relying on F061 two-arm rank) + C (exact executed verification), Lean P (five supporting lemmas pending CI), original conjecture O.** [Proof](Research/2026-12-03/hyperplane-carry/PROOF.md) commit ffd0056a9b956d2e7451c190427c166b78b65d2d, blob 97d32922c5e360ad6a00281c890471d27b053ee5; [audit](Research/2026-12-03/hyperplane-carry/AUDIT.txt) commit d9dc9a924913f4eb2d0f0a092996ece4f0c762f3, blob b0eeab8b02bdee561d17b91d6f41ceb47820c2ad; [Lean](../ResearchVerification/Friedland/HyperplaneCarry.lean) commit 0f07716cec19a144b3b8fda43d41dde7ea75daa6 blob 08b51fd316b9d263e4750eb210fc3e703d2ccc89 (exact local git blob match), active import commit 749520528d648baeee62d71dfd41a0ea175b83c7. Start ledger 19474268051030a212b1cf1887fabc64843ff467, source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Target Arxiv.0805.3777.isGenericRank_of_le_critical. F061 and normal-restriction Theorem 2 consulted.
- For a>=3,t>=2,t<=p<=b, h=(a-1)(t-1)+1-p=s(t-1), s>=1, d=at-p,u=b-p,D=ph+du, **generic marked/dummy corank delta=max(0,D-tq) for every q>=0**. All multiple-band sizes, both nonzero remainders, all prefixes. Removes prior +1 carry gap. Restriction N_i -> W* tensor z_i^perp is iso, W dim s. Separate each W coordinate into groups t and one small group m=p mod t; equality dummies (X_l,e_i-e_j) remove t dimensions each. Choose different small groups from distinguished t basis marks, so each residual v_l is supported on w=t-m dual slots. Cyclic slots l*w..(l+1)*w-1 mod t balance loads floor(sw/t) and ceil(sw/t), high slots freely permutable. Common Y_N=sum e_i, W coefficients beta_l^j for distinct nonzero beta_l give scaled Vandermonde, removing t per dummy. X*=sum X_l injects remaining normal variables into chosen high slots. Pure external prefix and prospective X* dummy from F061; choose low slots with maximal rank on external remainder. One mixed (X*,Y_N+Y_E) then if necessary one pure normal dummy kills intersection graph. Thus exact budget; no abstract rank additivity assumption. Generic common coefficients chosen by nonzero minors. This extends manual normal-restriction theorem, not independent of F061.
- Global sufficient condition c=t*g,r=p*g expected, p<=b, h positive multiple t-1, by common-minor gluing and lower bound. Example (6,14+21n,18+33n;r42+77n) n>=0, perfect/critical; t3,p7,s2, both remainders 1,2, separate ceilings always need extra dummy. Other proofs may overlap, no novelty count.
- GF1009/1013: 574 constructed systems, 116 literal local Jacobians, 168 both-remainder (112 multi-band), 42 two-final-dummy, 7 finite-field retries, 63700 integer balanced-slot cases. Four literal global Jacobians: 5x6x9;r15 rank270 and 6x14x18;r42 rank1512 at both primes. No floating ranks. Full code/logs/manifest in conversation ZIP. Local Lean/Lake/Elan absent (127), active import read-back verified, CI [47057119184](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47057119184) pending at check. Lean only five group/kernel/budget lemmas, not Vandermonde construction or geometry. Official checker and old repo untouched. Remain nonmultiple h (small normal residue), b<p, uniform initial seed, full geometry Lean and exact official target. Original conjecture open.

## 2026-12-03 手動 — complementary normal intersections / balanced equality batches
**M（一般数学証明）＋C（実行済み厳密検算）、Lean P（今回の幾何未形式化）、元予想 O。** [証明](Research/2026-12-03/complement-batches/PROOF.md) commit 8aa16215ee080e3e2de07e8c507ad746f1ac5329, blob 7d60b4d5b9c64320930c47f5e7e709b92bc6ada3、[検証](Research/2026-12-03/complement-batches/verify.py) blob fa5fe83615eeac0df04d8f0185dca8ec946eff68、[混合検証](Research/2026-12-03/complement-batches/mixed.py) blob 9c0872ece6e70a58c438e3d11dc09eda27119a9b、[ログ](Research/2026-12-03/complement-batches/audit.log) blob aab68026155939d3dc9cd41a4e739e9869cf4b05、[混合ログ](Research/2026-12-03/complement-batches/mixed.log) blob c5d6820ae91b9ca947fab30a7a30182aa59a6309。5ファイルlocal git blobとremote完全一致。開始台帳19474268051030a212b1cf1887fabc64843ff467、出典・VERIFICATION、F062とnormal-restriction参照。F062のCauchy背景配置を利用し、補空間の逆Cauchy評価を新規に証明。外部列のみF061/Euclidean poleの二腕定理に依存。
- a>=3,t>=3,1<=h<t,p=(a-1)(t-1)+1-h,b>=p,k=t-h,d=at-p,u=b-p。共通X*で全N_iの評価S_iはh次元、**任意subset Iで dim ∩S_i=[t-k|I|]_+、dim Σ S_i^perp=min(t,k|I|)**。t distinguished z_j=e_j、x_j=w_j e0+v_j e_(a-2)+e_(a-1)、k-1背景g_l、残a-3行のt-1背景。K_ij=(v_i w_j-v_j w_i)/(v_j-v_i)非零、補空間はe_iおよび(g_lj/K_ij)_{j!=i}。e_iの商で、g_lを外部の互いに素なs以下の支持に分け、v_i→1 (i∈I),v_j→2 (j∉I),w=v fの逆Cauchy極限で最大階数。g独立等は非零minor積、全subsetはラベル置換と有限開集合の積。任意部分空間に置き換えていない。
- b=p,0<=q<p,g=p-q,p=gm+r (0<=r<g): **[ph-tq]_+<=delta<=(g-r)[t-km]_++r[t-k(m+1)]_+**。各group size sにs-1実dummy(X*,e_i-e_j)、残存は評価の共通部分。均衡分割はこのequality forest方式内で最適（離散凸性）。q>=pなら0。下界一致条件はtg>=kpでp<=g floor(t/k)、tg<=kpでp>=g ceil(t/k)（等号時は両方）。q_floor/q_ceil両方成立なら全q厳密。**k|tなら全q厳密**、h|tは不要。さらにa=3,t>=5奇数,h=t-2,p=b=t+1で両整除条件がなくても全q厳密（q_floorのg3、q_ceilのg2）。k∤tかつt|kpのperfect予算ではforest方式だけは必ず欠損、一般のdummy配置や元予想の反例ではない。
- b=p部分が厳密な場合、D_N=ph,D_E=duに対してb>=pでceil(D_N/t)+ceil(D_E/t)項で全射、最適との差高々1。片方t可除なら全prefix最適、両非零余り和>tなら最小全射予算最適。さらにk|t,M=t/k,m=p mod M,r_E=D_E mod tについて**1<=r_E<=m<Mなら両余りのcarryを完全解消し全qでdelta=[D_N+D_E-tq]_+**。外部余りを次のX*評価で注入、z_i|R_Eの基底を含むm標識を残群に選ぶ。共通評価の残余R_N=∩S_iはR_Eと交わらず、単一の実混合dummyで両方消去。r_E>mの一般carryは未証明。
- 大域3変数族：任意M>=3,k>=2,L>=2,k^2(1+ML)偶数、a=k+2,t=Mk,h=(M-1)k,p=Mk^2,b=k^2(1+ML)/2,c=MkL,r=Mk^2L。d=2t,D_N,D_Eはt可除、h∤t,k|t。L個の幅tの局所全射を共通minor積で結合、完全次元・critical (a<=c<=b<(a-1)(c-1))、grank_C(a,b,c)=r。既存研究や文献との重複未確定、全原予想の新規解決数は主張しない。
- GF1009/1013、NumPy2.3.5/Numba0.65.1整数演算。664実Cauchy normal/eval/complement証明書、100 generic balanced setups・1320全q rank（1040期待rank一致）・170元Jacobian、10実共通pair大域block（4,18,20;r36と4,16,18;r32の両素数、dense全行列未実施）、18088整数族、16混合carry・348prefix・12元Jacobian。全指定検算成功。332 indicator摂動increment、1 generic retry。初回streaming起動未対応でファイル生成前に失敗、直接実行成功。ZIP FRIEDLAND_COMPLEMENT_BATCHES_20261203.zip SHA256 246188f9d48bb6a35182f24228d12813c4696a1e2bc2c3d25187ea3cc9764b68、6 entries CRC/内容一致。local lean/lakeなし、新規Lean候補/active importなし、公式PR未変更。
- 並行研究照合：終了時台帳に [hyperplane-carry](Research/2026-12-03/hyperplane-carry/PROOF.md) blob 97d32922c5e360ad6a00281c890471d27b053ee5 が追記済み、本文確認。同論文はh=s(t-1)任意s,b>=pで全carryを解消する別定理（今回の小h補次元と区別）。CI run47057119184 は確認時in_progress、代数補助5件のみ。今後、restriction縮約の残余h'に今回/F062/normal-lineを適用できる範囲と一般carryの接続を検討。残：非整除h,kでfloor/ceil条件外の真の非forest行列、任意混合carry、b<p、全大域結合・Lean幾何。元Friedland予想未解決。

## 2026-12-03 — exact restriction carry across a nonzero quotient normal space
**M (conditional general mathematical theorem; width-three repair from finite bases and proven growth) + C (executed exact certificates), Lean P (four algebraic lemmas pending CI), original conjecture O.** Target Arxiv.0805.3777.isGenericRank_of_le_critical. [Proof](Research/2026-12-03/restriction-carry/PROOF.md) commit fa5b1274880039cbd8b1c40b46acb3ea308f887d blob aced9089546073876cebb72c57705360f7e56ea5; [seeds](Research/2026-12-03/restriction-carry/SEEDS.json) blob 38af53ec38a9443191eee8e655b555776b07c38d; [independent replay](Research/2026-12-03/restriction-carry/replay.py) blob 6eeba03f47fbcae85c1eb4435e12f544dd32f353; [audit](Research/2026-12-03/restriction-carry/AUDIT.txt) blob 5b24e846d476496791af3764ae51c8522e2533d2; [Lean](../ResearchVerification/Friedland/RestrictionCarry.lean) commit d35705d173f87be056be159132bd72c91e8fb065 blob d2173022bce2f1008d54b2775306ad469e49a2dd (seeds/replay/Lean exact local git blobs), active import commit 9cb5294467e3f67d7a6ff7e57932e70241e39a57. Start ledger 03988e0ba3335f0803a31246e8f43ca4fa7341b8, source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Consulted normal-restriction, hyperplane-carry, complement-batches, F061/F062 and pinned rules.
- a=a0+s, a0>=2,s>=1,t>=2,t<=p<=b,h0=(a0-1)(t-1)+1-p>=0,h=h0+s(t-1),u=b-p. D0=p*h0+(a0*t-p)*u,DW=s*(tb-p),D=D0+DW. If quotient exact corank [D0-tq]_+ holds at floor/ceiling thresholds, then larger exact corank [D-tq]_+ for EVERY q. Thus arbitrary h reduces to h mod(t-1) without extra dummy; no divisibility required by lift. K->K_W surjective kernel K0, projected generic dimensions. Choose quotient independent prefix + prospective (X0,Y*) injecting E into R0; require all marked subset sums of SAME Y* nonzero. W prefix kills external columns, uses equality groups and balanced supports + scaled Vandermonde to leave rW high coordinate slots R_W, chosen transverse to R0. Lift quotient prefix: surjective on K0 hence new kernel restricts onto W residual S with kernel E. Single actual pair (X0+lambda XW,Y*) has evaluation G+lambda F, leading minor nonzero at degree rW. If rW+r0>t one pure (XW,Y*) kills remaining graph. Exact all prefixes, no abstract additivity. h0=0/1 and other exact F062/complement-batches regimes lift, with previously known exceptions.
- Width t=3,p>=3,p<=b,h>=0: all exact except prior defects (a,b,p,q)=(3,4,4,1),(3,5,4,3). Only exceptional quotient a0=3,p=4,b=4/5; repair larger a via six literal endpoint seeds a=4,5,6,b=4,5 at both primes plus exact a->a+3 growth by F061 (3b-p new dummies, independent new block, all prefixes). No b<p assertion.
- Illustrative unbounded perfect family: t>=4,j,n>=0,n>=j,a=4+t*j,p=2(t-1),L=1+t*n,b=pL,d=at-p,c=dL-a+2,g=c/t,r=pg. Critical sorted, abc=r(a+b+c-2). a0=3,h0=1, DW mod t=2,D0 mod t=t-2, separate ceilings lose one, exact lifting and common-minor block gluing give grank_C=r. May overlap existing work.
- Executed GF1009/1013 NumPy 2.3.5: 204 actual lift constructions, 14 original local Jacobians, 96 both remainders, 64 saved dummy, 32 two-final-dummy, 0 retries final suite. 1012 deliberately cancelling models repaired, 6 literal width3 seeds at both primes (3 generation retries), independent Python standard-library replay all 12 success. Four dense global original matrices full rank at both primes, 2886 arithmetic identities. Local full proof/code/log/manifest in conversation ZIP. Local Lean/lake absent 127. Prior HyperplaneCarry run47057119184 job144085446751 completed SUCCESS incl pinned coverage/build/kernel/axiom step, only five auxiliary lemmas. New [CI run47061890636](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47061890636) in progress at check, four algebraic lemmas only, not determinant or geometry. No old repo/official submission. Remain small h0>=2 outside exact regimes, b<p, uniform global seed, full geometry Lean. Original conjecture open.

## 2026-12-03 手動 — odd-width nested normal batches
**M（一般数学証明＋有限基底証明書）＋C（実行済み厳密検算）、Lean P（新規4算術候補未コンパイル）、元予想 O。** [証明全文](Research/2026-12-03/odd-nested-batches/PROOF.md) commit 1e2f82e3982f8cfb0f6af67e11cd1c53cfc4eea0, blob 5bc1e80c3eb8147b542d0ae550001fd50972eeb1、[実行コード](Research/2026-12-03/odd-nested-batches/verify.py) blob 9c714056fc73d758238411deb98b74a0eb7afb76、[実行ログ](Research/2026-12-03/odd-nested-batches/audit.log) blob edbb09cb5d56a77a1fce774454b2cf3fcac02100、[大域ログ](Research/2026-12-03/odd-nested-batches/global.log) blob d06e822ab729de1dd645b243a35b5f0423151100、[初回ログ](Research/2026-12-03/odd-nested-batches/initial.log) blob 62f27722ee092717875162d7db435958b7a2e53d、[Lean算術候補](Research/2026-12-03/odd-nested-batches/OddNestedBudget.lean) blob 26c1cd5ce1e93241686e573fb87e89d12ba1e8b9。全6ファイルのlocal/remote git blob一致。開始台帳03988e0ba3335f0803a31246e8f43ca4fa7341b8、出典de4c0efe6f5b15b0994c9d4acdd21c450c700c8e、VERIFICATION/RESEARCH_WORKFLOW、F062とcomplement-batches照合。主構成はF061に依存せず、任意外部幅の予算上界だけ二腕定理を利用。
- **全a>=4,h>=1,t=2h+1,p=(a-1)(t-1)+1-h** の実Segre normal N_i (dim h) について、任意の順序付きt標識、共通X*でh個の係数行Y_j（第j行supportは最初の2j+1 labelsのみ）のt*h正方評価写像が同型となる一般数学証明。a4,h1,t3のF062整数基底（両素数で3/3、元J rank69/72）からh帰納。a4で旧n=2h-1,p0=5h-4、Z=Z0+2。五つの新mark (e1,f1),(e2,f2),(e4,z01+f1),(e4,z02+f2),(xM,zM+f1+f2)。旧選択normal→旧normal全射、核の新plane評価1次元、全2label独立。新選択normalの旧射影W1,W2(dim h)がeval injective、和dim n、交差1。明示座標witness：各旧座標に2marks、h-2個の残りmarksを(e4,隣接座標和)に置き、二種のrow coefficientを交互0/1、最後3座標に追加z01,z02。混合markで新normal pairの和Lは2h次元、plane全体を含まない。旧nested Yで旧変数消去、残n個の変数の(2h-2)×n cross行列は任意1列削除minor非零（第j行に削除・前割当後も2j+1-1-2(j-1)=2 labels、相異なる比率を2個ずつgreedy割当）。核1次元の全係数非零、最終Yにより任意新plane方向を選べL外を取る。a>4は追加各A行にt-1背景marks、normalの追加行を消去。special unselected normal dimsは一般dimsでなくてもよい（選択minorと全generic dimsの非零積）。
- **b=p,全qでdelta=[ph-tq]_+**。p=Nt+s,0<=s<t、N個の正方群。余りのfloor(sh/t)=floor((s-1)/2) (s>0) はnested prefix support 2j+1<=sで独立、ceil(sh/t)=ceil(s/2) はpairの評価和dim2h (F062/補空間定理または本文の直接Cauchy witness)。floor/ceil両閾値で厳密、delete/addで全q。h>=2ならh∤t,(t-h)∤tなので従来整除条件外。a5,t5,h2,p=b15,q6はforest方式corank6だが実全域。b>=pでD_N=ph,D_E=(at-p)(b-p)、片方t可除なら全q厳密、常にceil(D_N/t)+ceil(D_E/t)で全域（最適+高々1）、両非零carry一般未証明。t|pでは座標rank-one pairによる外部列消去でF061不要。
- 大域結果：任意h>=2,L>=2,(h+1)(h+1+(2h+1)L)偶数で **grank_C(h+3,(h+1)(h+1+(2h+1)L)/2,(2h+1)L)=(h+1)(2h+1)L**。p=(h+1)t,d=2t,両予算t可除、critical/perfect、共通minor積で幅tブロック結合。例5×15×27,r45と6×14×36,r56。全軸無界、先行文献・他手法との重複未確定。
- GF1009/1013 NumPy2.3.5/Numba厳密整数消去：2基底、14実帰納構成(h2..8)・全削除minor・選択normal射影・plane結合・転置rank、40一般p配置(a4..7,h1..5)、494 floor-prefix/ceil rank、34元Jacobian (2+4+28)、6共通因子大域block（5,27,15;r45,rank675各block、dense全体未実施）、16428族算術。初回streaming起動失敗、次の初回検算は特殊背景の非選択normalをgeneric寸法と扱う検算assertが誤り、実normal次元和に訂正して全宣言suite成功、1013,h8で1 retry。a3可変Xの探索36例でcorank1（有限体の観察であり複素一般欠損の証明ではない）。完全ZIP FRIEDLAND_ODD_NESTED_20261203.zip SHA256 444286ab95ddd0540eda4cdfd1340beefc3dee017d5d581e1d6193388ef5e0c4、7 entries CRC/manifest一致。local lean/lakeなし、今回は算術候補をarchive保存、active CI/公式提出変更なし。
- 並行照合：終了時 [restriction-carry/PROOF.md](Research/2026-12-03/restriction-carry/PROOF.md) blob aced9089546073876cebb72c57705360f7e56ea5 を読み、既存台帳の追記を保持。これと今回の基底を組み合わせると t奇数、h_total=(t-1)/2+s(t-1), a0=a-s>=4、b=p（または縮約後のD_N,D_Eの片方t可除）で全q厳密にlift可能。両者の紙上定理による系であり、独立な検算件数として二重計上しない。先行HyperplaneCarry run47057119184、RestrictionCarry run47061890636は今回completed/successを確認、補助代数定理のみ。
- 残：t=2h+1以外の非整除比率の一般nested構成、a3のsquare batch、両非零carry、b<pの従属B、全大域予算・幾何Lean形式化。元Friedland予想未解決。

## 2026-12-03 — equal Cauchy groups / Fourier spanning trees / genuine odd marked defect
**M (general paper theorems) + C (executed exact certificates), Lean P (six algebraic auxiliaries pending CI), original conjecture O.** Target Arxiv.0805.3777.isGenericRank_of_le_critical. [Proof](Research/2026-12-03/cauchy-fourier-obstruction/PROOF.md) commit c0db59791eed506e6c29a8ab56af285e9bfd2f6e blob 9efa271d7288bc954f4b56134597c6e089492c24; [audit](Research/2026-12-03/cauchy-fourier-obstruction/AUDIT.txt) commit 04ff31d16f2633fa192a28ae8641c8b7cff82ed7 blob 1cc6b4b6099b5a46127af542364734328d80e4dd; [Lean](../ResearchVerification/Friedland/CauchyFourierObstruction.lean) commit 604769c9b837fa2f1ac59f27e13f73400b1dc386 blob 07e94072a0f74e70a674b4117b410a10f617ed2c (local exact blob), active import commit b43ae1034fb4db45c3a2695ba7e32a2ed25c6ab8. Start ledger 2a6831af4f42a027bc475c2b5f4c02d89cb57c57, source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Consulted F062, restriction-carry, odd-nested-batches, verification/workflow.
- For a>=3,t>=2,1<=h<=t-1,p=(a-1)(t-1)+1-h>=t,b=p, if (h+1)|t then **delta=max(0,ph-tq) every q**, all h and group sizes. Cauchy normal specialization with h+1 groups, U indicators, f constant per group: target-l independent variables have columns Y_i tensor Cauchy vectors, rank min(q*m_l,s-n_l) simultaneously by private target minors in shared Y. Balanced selected counts with equal m_l imply min(tq,hs) for every partial batch s<=t, then common-minor gluing over all p. General unequal groups achieve sum minima; square t batch cannot be perfect in that specialization if (h+1) does not divide t.
- Fourier square: t=(h+1)m+delta, 0<=delta<=m, m>=1, delta=0 or h even. Use roots of unity s_i, v_i=s_i^(-1), f_i=s_i^(m+delta), U_ik=s_i^(km), Y_ri=s_i^(rm). Fourier blocks of polynomials P_k=(X^(m+delta)-1)(1+...+X^(km-1)), consecutive column differences yield reduced incidence matrices. All h sampled step-m edges connect h+1 vertices by high single cycle, low two alternating parity cycles and wrap analysis. For h odd, nonzero delta, this particular construction fails. Square exact for t|p, all b>=p by coordinate external construction; all even h with t>=h(h+1) admit square. h=2 all t>=4,t!=5,b=p all q via one-dummy arbitrary group sizes + two-dummy square restrictions. t=5,a>=4 from parallel odd-nested theorem. General nonzero carry not asserted. Example original perfect family n=t-h,a=n+2,p=nt,c=tL,b=n(n+c)/2,r=pL,L>=2,n>=2, parity condition, with B hypotheses; e.g. (9,140,33;r231). Other proofs may overlap.
- **Actual infinite defect:** for EVERY k>=1, (a,b,t;p,q)=(3,6k+1,4k+1;6k+1,3k), h=2k, expected corank0 but actual corank>=1, including arbitrary varying X. If full, complementary block t'=2k,p'=3k,q'=6k+1 is full: h'=k-1 and A, explicit external 2-coordinate block pair cancellation, separate budgets sum <=6k+1. Glue to 3×(6k+1)×(6k+1) rank9k+1 full derivative, contradict Koszul flattening rank<=18k+2 vs witness dimension18k+3 (I,D,S slices, invertible diagonal/cyclic commutator). This is an auxiliary defect, global odd square is excluded from original conjecture. Exact corank1 at k=1..6 by lower obstruction and explicit modular certificates, uniform upper bound one unproved. Important: do not assume all under-marked small residual seeds are nondefective.
- Executed integer tree shifts 272445, odd specialization obstruction cases1239; Fourier26 (24 actual normal reconstructions), group870 (46 actual normals), literal local Jacobians14; defect24 endpoint matrices common/varying X, 12 literal Jacobians k1..3, 12 external and 12 Koszul constructions. No floating rank in saved audits; exploratory float search only generated candidates. Failed k1 full-rank exploration not treated as proof; replaced by universal Koszul argument. Full proof/code/coefficients/logs in conversation ZIP. Local lake exit127. Previous RestrictionCarry run47061890636 job144099162817 completed SUCCESS incl pinned/build/kernel/axiom step, only four auxiliary lemmas. New CI [47071489379](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47071489379) in_progress at check. Six algebraic auxiliaries only, not graph case analysis, Cauchy geometry, rank obstruction/gluing or original theorem. No old repo operations/official submission. Remain all remainders, odd h repair, general b<p, true defect-aware global reductions and full Lean.
