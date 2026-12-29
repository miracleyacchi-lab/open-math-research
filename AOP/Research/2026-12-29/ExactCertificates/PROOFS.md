# AOPの厳密証明書と混合オーナー分割

状態：数学的補題＋有限証明書の独立整数検算。全AOP予想、全階数分類、Leanカーネル検証はいずれも主張しない。長方形H3の既存ソースは読取りのみ。研究ブランチで他のAOP担当と共有するための最初の独立モジュール。

## 1. 対象と厳密証明書

体は標数0（応用は複素数）。正整数ベクトル次元を `n=(n_i)_{i<k}`、`P=∏n_i`、`D=1+Σ(n_i−1)` とする。full labelは実際の同一組 `(x_{h,i})_i`、i-arm-only labelは `(x_{h,j})_{j≠i}` を持つ。列は `x_0 ⊗ … ⊗ e_{i,t} ⊗ … ⊗ x_{k-1}`。全ての成分積はこの同一labelから作り、各armを独立ランダム行列に取り替えない。元行列はfull labelごとに全 `Σn_i` 列を保持するが、接空間次元上限はDである。x_i≠0なら各腕の共通根線を一つ取り、残りは因子ごとの補空間で直和にできる。

s full labels、u_i i-only armsの期待上限は `r=min(P,sD+Σu_i n_i)`。選んだr行r列から整数小行列を再構成し、det≠0（例えば固定整数評価でdet mod p≠0）なら期待ランク。整数評価のdetは整数で標数0へ持ち上がる。各entryは多項式なので、同じminorが非零となる非空Zariski開集合と各因子非零の開集合が交わる。s≧1・u=0の射影secant次元はTerraciniによりこの一般ランクの1減。s=0は補助型としてアフィンランク0の場合も許す。小行列がrより小さいと下界だけで、mod pで階数が落ちても標数0の欠損は証明しない。

**固定一状態についての有限完全性。** 任意のt×t minorは各変数次数≦t（全次数≦t(k−1)）、整数係数の絶対値≦t!。後者は各entryが係数1の単項式または零で、Leibniz和にt!項しかないため。非零多項式は各変数t+1個の任意の相異なる候補から成る直積上でどこか非零になる。変数ごとに一変数根数の上界を帰納適用すればよい。よって `{1,…,t+1}` だけで真のt-rank witnessを全探索できる。素数 `p>max(t+1,t!)` なら非零多項式minorが少なくとも一つ非零係数を保つので、同じ有限体格子でも完全である。一方、実用の小いpは正の証明書としてのみ使う（失敗に結論なし）。t=0は空minor=1。これは**一つの固定formatの原理的有限判定**であり、無限領域の有限還元／計算量の実用性／全AOPの証明ではない。

## 2. AOPの同符号分割の健全性

軸jの空間をU⊕Wに分け、各full labelをどちらか一方の実支持へ置く。i≠jの外部i-armはその固定j因子をどちらかへ振り分け、元j-armは両側へ出る。ある側の子は `s_l` own full、i≠jの配分 `u_{i,l}`、j-arm `u_j+s−s_l` を持つ。外国full labelの反対側寄与は専らj-armで、元の同じ他因子に依存する。実列・行は並べ替えると二つの子の直和。各子の局所変数は共通親パラメータからの座標射影で全て得られる（子間の独立は不要）。各子の非零minorを同じ親多項式環に引き戻し、積が非零だから両者を同時に達成できる。

予算 `E_l=s_l(D−n_j)+(u_j+s)n_{j,l}+Σ_{i≠j}u_{i,l}n_i`、room `R_l=P_l−E_l` は加法的。両子が親と同じ符号（零含む）で期待ランクを達成すれば、`min(P_U,E_U)+min(P_W,E_W)=min(P,E)` から親も期待ランク。これがAOP Thms 3.4–3.5の行列版。各非自明splitで両子の `Σ(n_i−1)` が厳減。辺1は対応armをradialとして扱い、他armの重複数も保存し、単に他因子と合体させない。

**網羅性障害。** 全因子次元2、k個、u=0なら、唯一の分割幅は1+1。片方のown count t に対して `2R_U=R+(s−2t)(k−1)`。両子が親と同符号なら `|s−2t|(k−1)≤|R|` が必要。s奇数かつ `|R|<k−1` のとき初回から一切分割不能。例えばk=5、s=5、R=2。さらに整数m≧2、h=2^m、k=2^hを取ると `2h∣k`、`2^h≡−1 mod (k+1)` だから `2^k≡1 mod (k+1)`。よって `s=(2^k−1)/(k+1)` は奇数のfloor、R=1。CGG定理4.1で全て真の非欠損だが、どれも初回split不能。従って「同符号分割だけ＋固定有限セル数以下の証明書葉」は**無限に不完全**。無限族の既知定理を葉として利用するか、追加の分割規則が必要（Fibre数を増やした同一の二分割の繰り返しでは解消しない）。

4階の別の具体例 `(2,3,3,3;s=7)` はP=54,D=8,R=−2。u=0で子roomは `w(P/n_j−s)−t(D−n_j)`。幅1（次元2）では法6で2、幅1又は2（次元3）では法5で1又は2。許容roomは−2,−1,0なので全て不可能。この状態も同梱の54×54整数minorで真の充満を確認した。

## 3. 混合オーナーの厳密商接続

同じ軸jをU⊕Wに分割し、q個だけj因子を `u_h+w_h` として両側支持（混合）にする。それ以外は§2。両側の基底列空間 `B_U,B_W` はexclusive full/auxの全列に加え、全混合labelのj-arm（各側に投影したもの）を含む。ここまでは完全直和。各混合labelの他因子積 `p_h=⊗_{i≠j}x_{h,i}` におけるrest tangent空間 `T_h` は次元 `1+Σ_{i≠j}(n_i−1)`、`p_h` はradial線。残る実列は `v⊗(u_h+w_h)`（順序調整）で、radial列は基底に既にある。従って同一domain `H=⊕_h T_h/⟨p_h⟩`（次元q(D−n_j)）から商 `Q_U=(V_rest⊗U)/B_U`、`Q_W=(V_rest⊗W)/B_W` への二つの線形写像 `g_U,g_W` が定まる。

**実増分は厳密に** `rank(g_U,g_W)=rank(g_U)+rank(g_W|ker g_U)`。これは第一射影 `im(g_U,g_W)→im(g_U)` の核が `{0}⊕g_W(ker g_U)` だから。双対でも `rank(g_U)+rank(g_W)−dim(im(g_U*)∩im(g_W*))`。従って全ランクは `dim B_U + dim B_W + rank(g_U,g_W)`。算術roomが異符号でも、元の同一labelが作る商写像でこの増分を認証できれば閉じる。個々の写像の最大階数だけでは核の交差が分からないので不十分。大きいfull matrixの代わりにこの小さい共通domainのminorsで証明を検査できる。

**実例（独立整数リプレイ済み）**：5階全二次元、s=5、一軸の最初2ずつを `e_0,e_1` 支持、最後を `e_0+e_1` とした。同梱の物理座標で各側の基底にはown 2×5、foreign2、mixed j-arm1、計13の上限。二つの13×13 minorがそれぞれdet −414720、108988416であり、各基底のrankが13。親の30×30 minorはdet 3467372396544。期待ランクが30なので、同じ物理行列において真の混合増分は4=dim H、すなわち混合写像は単射。これはCGGで既知の非欠損点の構成的再証明で、全formatの混合写像供給を示していない。

## 4. 一方向補助腕付きの厳密な薄軸定理

任意kについて一軸の次元n、他因子積のambient P、他因子の単一接空間次元dとし、同一軸だけのaux armsをu個持つとする。 `1≤s≤n` の一般アフィンランクは

```
(n−s) min(P,s+u) + s min(P,d+s+u−1).
```

証明：s個のfull labelの当該軸因子が独立な非空開集合で基底へ移せる。行slice共通の部分はs+u個の他因子rank-one積のspan Wで、generic rank `min(P,s+u)` は異なる座標rank-one積で達成。own slice hにだけ、同じownerの他因子接空間 `T_h` が付加される。own pointを全因子e_0に取ると `T_h` は他因子のうち高々一つだけ異なる座標積d個を張る。残りs+u−1個を未使用座標積に採って、`W+T_h` の上限 `min(P,d+s+u−1)` に達する。各sliceの達成minorはいずれも同じ他因子変数環の非零多項式であるため、有限積により同時達成する。これは各sliceが別の共有点を選ぶとの誤推論を避ける。s=0ならランク `n min(P,u)`。また `s+u≥P` であればs≤nを使わずWが全空間となる。この定理はunbalanced既知結果の独立導出に使える補助型で、文献上の優先権を主張しない。

## 5. 正負の検証例と既存資産

- 実行：`python3 verify_certificates.py certificates.json`。整数Bareiss消去で9件と追加の二基底minorを検算。入力は物理座標と行列の行/列番号（0始まり）、証拠と実装は別の生成経路。外部数値ライブラリ不要。Python検算をLeanカーネル受理とは呼ばない。
- `(P^1)^4,s=3`：三点を各P¹上で0,∞,1に送れる開集合を取る。最初の二接空間がHamming重み0,1,3,4の10行を取る。残り重み2の六行では、3点目の腕がK4の辺–頂点incidence列を張る。この4列は独立（`a_i+a_j=0` が全辺で成り立つなら三角形と標数0により全a_i=0）。定数列は四列の和の半分。従ってアフィンrank14、期待15で、射影次元13（期待14）。上界はこの数学証明であり、mod 101で14だったからではない。s=2がrank10、s=1がrank5は同じ支持で直ちに分かる。s=4の全充満は独立整数minorも確認したのでs≥4も全充満。
- 同梱旧H3混合腕leaf `(2,2,3;0;3,3,0)` と新コードの任意階index conventionが一致する。既存Git固定コミット `bc1d81d8fc7d682cf829aa767a37f898dbeffad2` の `Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave26/Addendum/Core/AOPClosure` の `SplitGlue26.lean` と `SplitFin26.lean` を直接確認。旧 `realized_split` は実第3軸・全射性を消費、`route_sound` は明示入力 `smallLeaf : NatRealized 2 2 3 0 3 3 0` と既存routeを消費。計算による全文類の存在定理でも、準充満葉の独立性でもない。 `SplitShare26` の共有多項式論理、`SplitSupported26` と `MatrixBlock26` の実列再配置は最優先再利用対象。旧関係結果については同コミットの `Friedland/Research/2026-12-08/all-residue-receivers-and-critical-rounding/residue_literature_audit/C3_AND_FREE_C3_AOP_PROOF.md` と `…/uniform-core-and-global-closure/literature/CORE_THEOREM_SCOPE_AND_AOP.md` も確認。後者のsupport制約下でminorが消え得る警告は混合ノードに適用する。
- 別チャット報告でClaudeH3Fullの `check_sound`、辺1、mod逆行列葉の健全性を確認したが、添付ZIPは現在の添付参照権限で読込不能。ソース本体を読んだ／再実行したとはしない。

## 6. 将来のLean実装境界

`State`（各因子次元、full数、aux数）をindexにした証明木で、(a) 実座標評価・minor、(b) pure split＋同符号、(c) 混合node＋同一商写像証明書、(d) 例外/既知無限族を依存として明示、(e) 臨界floor/ceilの両端から全階数への単調性、を別コンストラクタにする。正の証明書と欠損上界は区別する。旧H3は(A2)全射のみを要求しているので、その `check_sound` の名前だけで下側の単射性、完備性、全AOPを得ない。次の課題は `q=1` 混合補題の同一物理商での上限を達成する一様構成を作ること。必要に応じてCGG §3–4の奇数floor/ceilで、double pointの微分を組織的に分割するHorace法を比較する。

一次出典： [Abo–Ottaviani–Peterson, Def. 3.2, Thms 3.4–3.5](https://arxiv.org/abs/math/0607191)； [Catalisano–Geramita–Gimigliano, Thm 4.1/4.2](https://arxiv.org/abs/0809.1701)； [Gesmundo, reduction trees / room and safety](https://arxiv.org/abs/1209.1732)。上記の無限算術障害および混合証明書インターフェースは本作業で明示した導出であり、文献全体の優先権査定ではない。
