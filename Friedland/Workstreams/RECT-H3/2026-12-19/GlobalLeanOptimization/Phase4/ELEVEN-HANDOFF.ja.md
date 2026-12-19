# ElevenCore 引継ぎ：固定支持の反例と実 Gale 曲線
2026-12-19。数学・設計資料。Lean実装、ビルド、別チャットへの送信は行っていない。既存宣言は第3版 TYPES-v3 と公開 pin 32066b278cf308f941c30ba94b67afad085b5cc6 の `Lean-Item4-Checkpoint/src`、別系統の ElevenCore は 44444ad2b37ab88b1f32330e544027de08c1e8cb。非公開草稿に K を付けない。

## 1. 採用禁止の推論
「実 Gale の全写像が最大階数」「普通の制限リフトが存在」「w>0」から「全てのラベルについて支持を固定したリフトも全射」とはならない。

明示反例：W=ℂ³、P=xy 平面、Γ の行は (1,0,1,1),(0,1,1,2)。K₁=span((2,4,0),e₃)、K₂=span((3,7,0),e₃)、K₃=span((1,1,0),(1,0,1))、K₄=span((1,3,0),(0,1,1))。線形写像 A:⊕Kᵢ→W² は (F₁+F₃+F₄,F₂+F₃+2F₄)。F=(−(2,4,0),−(3,7,0),(1,1,0),(1,3,0)) は非零核で P を張り、各 P∩Kᵢ は1次元。従って w=dim P−dim(P∩Kᵢ)=1。全 A は全射：K₁を第1成分、K₂を第2成分で除いた残りの平面条件は、それぞれ法線 (−2,1)、(−7,3)。K₃の P 外方向 (1,0,1) と K₄の (0,1,1) に対する係数行列は [[−2,1],[−7,6]]（det=−5）。しかし A|⊕(P∩Kᵢ) は4次元から P²（4次元）への写像に非零核 F を持つので全射でない。これは抽象的な固定ペア反例で、当該 H3 の反例ではない。

正しい障害：普通の onto A:X→P^h と支持速度 D:X→Z があれば `P^h/A(ker D) ≃ range D/D(ker A)`。いずれも X からの全射の核が ker A+ker D。右辺が零という別証明がない限り、縦の全射は使わない。`hX_compat` に最終の降下をそのまま仮定した草稿、`∀ i, Z ≤ K i` で w>0 を排除してしまう草稿も採用しない。

## 2. 核曲線は新規実装不要：既存定理の数学
A(t)=fixedPairGale B(Γ+tΔ)=A+tE とする。Af=0、Ef+Ag=0。定数圧縮 P₀ A Q₀=I_k を取り C(t)=P₀A(t)Q₀, d(t)=det C(t)。次の多項式分子を取る。
```text
N(t) = d(t)(f+t g) - Q₀ adj(C(t)) P₀ A(t)(f+t g)
```
d(0)=1、A(t)(f+t g)=t²Eg なので、N(0)=f、[t]N=d₁f+g。d≠0 と rank A(t)≤k で、A(t)Q₀ の像は A(t) の像に等しく P₀ はその像上単射。adjugate 恒等式から P₀A(t)N(t)=0、従って A(t)N(t)=0。正規化 N/d の1次係数は g。Γ の行階数も1つの非零ピボットのガードに加える。この論証は `ProjectiveFixedPairGale130.genuine_kernel_arc_of_maximal_line` と `actual_fixed_pair_gale_arc` の既存経路。adjugate はこの理論上の公式であり、大きな有限体証明書で実際に計算する指示ではない。

順に `literal_max_implies_gale_max351`（canonical Γ を実標点・固定 B と一致させる）→ `support_rows_in_gale_range294`（普通のリフト）→130（同じ核曲線）→ `support_motion_readout133`、297/549（実フレームの rank/covector）。`full_literal_word_support551` は full support のときだけ。B1を別の一般ランク定理として作らない。

## 3. 動く支持の降下：切断1本を省ける証明
同じ actual conormal の分子フレーム W(t) を取り W₁=sW₀+V。固定ペアの実テスト Qᵢ の核を Kᵢ とし、p∈P∩Kᵢ を p=W₀u と書く。QᵢW₀u=0。同じ主開において rank QᵢW(t)≤rank QᵢW₀ なら、`polynomial_first_coeff_relation295` を QᵢW(t) と u に適用して QᵢV u∈im(QᵢW₀)。したがってある u′ で Qᵢ(Vu−W₀u′)=0、よって Vu∈Kᵢ+P。これが交差の motion の降下であり、各 P∩Kᵢ の局所切断を個別に作る必要がない。`stationary_pair_restriction358` はこの計算の実装例。`stationary_exact_rank_guard364` は affine marks の範囲で使うので、任意の Γ 由来の有理曲線へ仮定なく当てない。

共通ガードの作り方：同じ fixed-B の最大階数主開上で、非零ピボットの自由座標 u による核フレーム J(Γ) を取り f=J(Γ)u。記録の分子、rank W と各 rank QᵢW の最大小行列の分子、元の pivot をこの同じ座標環で掛ける。各分子が非零と証明されれば積も非零。選んだ基点で分母は非零、自由係数を読み取れば上の曲線を同じチャートの中で追える。各最大を別の点のまま足さない。

## 4. 残る正確な研究課題
幾何的に未確定なのは「ElevenCore の実 B,Γ,共通記録の合法な chart で、(i) 各非零 guard と actual record derivative の非零性、(ii) 同一の actual fixed-pair arc 上の制限極大、(iii) 最終の費用矛盾」を一緒に供給すること。上の純粋な固定-B 論証は (i) の実記録条件を自動では保証しない。ordinary lift と curve、線形降下は実装対象から除外し、同一基点への読戻しを owner とする。直接の縮約接行列の全射が別に得られた枝ではこれらも不要。最終型は Strict 11 b c、L(11,b)+5≤c、3b<E、70≤b、2L≤c+5 から SpanAt 11 b c（第1版 E11 の型）。この終端は現時点で未証明扱い。
