# 固定 dyadic layer における全 source closure・奇数 order の履歴監査

監査日: 2026-12-06。参照 main: `5dae4e70c4ff0c6331cb6eec7156e09d9b58551f`。参照台帳 blob: `48c5f709af32b69d5365c8353746e21150a2b805`。

## 1. 結論と確認範囲

全 source closure の決定性、一意な ordinary supply、奇数倍への衝突継承、同時に現れる packet の子孫集合の互いに素性は既出である。固定した低い葉が異なる解の異なる packet に繰り返し現れる可能性も、先行の leaf-packet attribution が明示的に未解決としている。この反復からは、その二つの packet を同じ source に載せる lcm 指数が禁止される。しかし個々の指数の無限族は排除されない。

今回の **全 divisor packet を頂点とする compatibility complex** と **ordinary 違反が unary/pair に局所化する表現**、および整数予算 B に対する **証明書 rank ≤ max(2,B+1)** は、今回精読した原本には同じ明示形で見当たらない。いずれも既存の exact supply 原理と非負整数重みからの整理として述べるのが適切であり、新しい全域上界や finiteness 定理とはしない。

19本の原典（18文書・1プログラム）を immutable ref から取得し、今回それぞれ全文を読んだ。一覧・完全な Git blob・取得 URL は `history-manifest.json` に記録した。以下の H01–H19 はその ID。最新台帳は対象語による検索と関連箇所の精読に用いたが、全行読了ではない。過去の整数探索・Lean 検証は今回再実行していない。古いローカル tree は場所の発見だけに使い、引用原本はすべて上記 main に固定した。DeBoer/Hargrave は今回再取得していない。

なお、台帳 §18 の別個の `source-general` / `manual-cyclotomic-source` アーカイブ原本は今回回収できていない。H01 の `general-order-proof` は主として **素数である Aurifeuillean 因子 S の successor** に関する論文であり、その欠落原本と同一視しない。直接 source に関する継承は H14、具体的な全最小 source 利用は H02、全 packet の exact order は H16 で原典確認できる。

## 2. 定義と対象

ordinary prime は 2,5 以外の素数。正の a,e と相異なる ordinary primes の有限集合 P に対して

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p \tag{E}
\]

を用いる。ordinary prime の右辺付値はちょうど1なので、左辺の source と ordinary row p+1 全体でその供給は一度だけである。ordinary child q | p+1 は q<p。真の source roots からの全下降閉包 D₂,D₅ は互いに素な完全森林となる。

\[
X=v_5(2^a+1)+\sum_{p\in D_2}v_5(p+1),\qquad
Y=\sum_{p\in D_5}v_2(p+1)=\lfloor X\log_2 5\rfloor.
\]

H2 は (E) に追加の指数条件を課す。特に **e 偶数を含む**。H02、H05、H15 のうち odd-e を仮定する定理を全 H2 に拡張してはならない。

この監査で固定する dyadic layer は b=2^k、a=bu、u 奇数である。「order の奇数部分」は ordinary source root p の ord_p(2)=2bd における odd d を指す。源指数 a 自体と k=v₂(a) を混同しない。

## 3. 原典で確認した既出結果

| 原典 ID・日付 | 確認内容 | 今回残すべき限定 |
|---|---|---|
| H13 exact support generation, 11/29 | 全 ordinary support は二つの source の決定的な全下降閉包。その固定指数対で候補は高々一つ。source/parent 両方からの供給を禁止。 | 各固定 (a,e) の決定性であり、全指数の有限性ではない。 |
| H14 same-source successor collisions, 11/29 | p,q が同じ β^d+1 の ordinary 根、q | p+1 なら全奇数 t に対する β^(dt)+1 を排除。e の奇偶を問わない。一般定理と具体的経路を区別。 | 一つの有限 seed の排除から、全ての odd index を覆うとは言えない。 |
| H01 general-order-proof, 12/1 | exact order によって強制された素数の全子孫で平方・二親衝突を検出し、指数約数条件を満たす無限族へ持ち上げる。 | 主な Aurifeuillean S+1 利用は S が実際の素数頂点である仮定を必要とする。 |
| H07 divisor-chain-cap, 12/2 | a=2s の全奇偶 e で q | s の明示排除。3,5,11 の混合対は 7 の再供給、25・27・121 は対応する平方/二親障害。任意 nested odd divisor chain の packet 分解と付値予算。 | mixed pair による禁制は既に具体例がある。一般 graph 表記を方法そのものの発見としない。 |
| H02 source-free-prefix §4, 12/4 | p が真の source root なら、その minimal order index の **全 source factors** が必要。全奇数倍に対して inherited divisor filters と不適格因子を使う。 | odd e 限定。p≤10^6 等は処理した root 候補範囲であり、指数全域の root-size 上界ではない。 |
| H03 COLLISIONS, H08 DIVISIBILITY, 12/4 | 各 distinct ordinary label を一度だけ展開する canonical closure。展開順序によらない。奇数倍への closure 包含と multiplicity 単調性。二源 deficit の片座標単調性。 | 同じ頂点を複数の経路で見つけても p+1 を再展開しない。2/5 は ordinary capacity one ではない。 |
| H06 prime-power-budget, 12/2; H16 charged-order-quadratic, 12/5 | 各 d | u の Q_d=Φ_(2bd)(2) の全森林は actual host 内で互いに素。full supply の一意性から各 ordinary packet root の exact order は 2bd。全 charge は加法的。 | 単独 candidate packet の root に exact order を先に仮定しない。 |
| H04 divisibility-transfer, 12/5 | actual odd-multiple chains は固定 X で高々二つの指数、X≤K で高々2K。high dyadic の唯一残る同 X 増大形も分類。 | 非可比な実解族や source-divisibility antichain は除外されない。 |
| H17 low-transfer-cone, 12/5 | 各 finite subfamily に actual common odd-multiple upper host がある bounded-X 族には一様 cardinality bound。intermediate subsources は (E) を満たさなくてもよい。 | 共通の **整数** lcm があるだけでは不足。actual source host の供給・abundance を満たす必要がある。 |
| H18 leaf-packet-attribution, 12/5 | bounded X で a が無界なら、一つの有限低葉集合の葉が無限個の distinct marked packet label に帰属。異なる labels の ordinary roots は異なるが、異なる解の descendants は重なり得る。 | one n の unique supply は across n の global unique attribution を意味しない、と原文が明示。 |
| H15 CROSS_SOURCE, 12/4 | 固定 ordinary binary forest と反対 source の直接 overlap だけを調べる検査は、十分多くの大きい trial exponent を通す。 | 真の全五進 closure と両予算を満たす例を作ったわけではない。 |

### 古い lcm/約数条件との距離

任意の ordinary prime p について、ord_p(2) が偶数なら d_p=ord_p(2)/2 と置く。p | 2^a+1 は a/d_p が奇数のとき、かつそのときに限る。複数の p_i が同時に source roots になるためには v₂(d_p_i) が一致し、その共通 dyadic layer で L=lcm(d_p_i) を使うと、成立指数は L の奇数倍となる。

この trigger 自体は既存の位数・奇数倍原理の直接の形である。H19 の bounded scan は parent p の minimal index d_p で child q も source になる具体的 certificate を列挙しているが、一般的な pair lcm / flag complex の定理を書いたプログラムではない。今回の recent_audit 担当とも照合し、source_chain / ancestor_probe 原本に certificate rank の明示定理は未確認との報告を受けた。

## 4. 全 packet compatibility の正確な整理

以下は既存 supply 原理からここで再構成した一般補題。新しい H2 上界ではない。

### 4.1 任意 source factor の局所合法性

正整数 Q の ordinary prime divisors から始め、各 ordinary label p を一度だけ展開して p+1 の ordinary factors を加える全閉包を C(Q) とする。重複や衝突を見つけても、定義上は全閉包を取る。各 r∈C(Q) に対し

\[
\nu_Q(r)=v_r(Q)+\sum_{p\in C(Q)}v_r(p+1).
\]

Q を ordinary-supply admissible と呼ぶのは、すべての r で ν_Q(r)=1 のときである。到達可能性から ν_Q(r)≥1 なので、≤1 と同値。これは 2,5 の予算を課さない必要条件である。

有限個の source factors Q_i について

\[
C\!\left(\prod_i Q_i\right)=\bigcup_i C(Q_i).
\]

さらに積が admissible であることは、各 Q_i が admissible であり、C(Q_i) が pairwise disjoint であることと同値である。

**証明。** 一方向の単体合法性は各 source factor と各 row の供給が積の場合にも残ることから従う。二つの閉包が交わるとき、最大共通 ordinary label r を取る。それぞれの閉包内で r は source occurrence またはより大きい ordinary parent から供給される。両方が同一 parent なら、その parent は r より大きい共通頂点となり最大性に反する。したがって、二つの source occurrence、source と parent、または異なる二 parent のいずれかで r が二度供給される。逆方向は、閉包が互いに素なら source と row の各 ordinary supply が自分の閉包内に収まり、単体付値1が保たれることによる。ここで共有 row を二重に展開する誤りを用いていない。

### 4.2 固定 b に対する flag complex

odd d≥1 に対し

\[
Q_d=\Phi_{2bd}(2)=\Phi_{2d}(2^b),\qquad C_d=C(Q_d).
\]

単体 admissible な d を頂点とし、d≠f の間に C_d∩C_f=∅ のとき辺を置く。有限集合が face であることを、その全頂点が pairwise adjacent であることと定める。この complex は定義上 flag であり、前補題により **その有限 packet 積が ordinary-supply admissible であることと完全に一致する**。C_d=∅ の packet も許す。

\[
2^{bu}+1=\prod_{d\mid u}Q_d
\]

なので、全 source の admissibility は **Div(u) 全体が face であること**と同値である。任意の selected roots または top packet だけの検査ではない。u の約数族には、別々の候補でまだ見ていない mixed-divisor packets も含まれる。

重要な反例: b=1,d=3 の単体 Q_3=Φ_6(2)=3 は admissible だが、ord_3(2)=2≠6。Div(3) が Q_1=3 も要求するため、full source では二重供給になる。したがって候補頂点を作る前提として exact order 2bd を仮定してはならない。actual full source の合法性が確認されてからは、H16 の論証どおり exact order が従う。

### 4.3 禁止 odd divisors と lcm

全 source が admissible でない odd u の集合は divisibility-upset である。その生成子として

- 単体不適格 packet の index d。
- 単体適格だが C_d∩C_f≠∅ となる pair の lcm(d,f)。

を取れる。なぜなら d,f が同時活性化されることは lcm(d,f) | u と同値だからである。極小禁止 odd divisor の集合を取ることで重複を除けるが、それが有限であることや最大値が有界であることは得られない。

また、二つの **全最小 source** の閉包が交わること自体を bad としてはならない。それらは共通の divisor packet を一度だけ使う場合がある。重複を数えずに全 Div(lcm) を活性化して判定する。互いに素であるべきものは同一 source に別々の factor occurrence として現れる packet 森、または distinct true source roots の森である。

### 4.4 予算を加えた証明書 rank

単体適格 packet に非負整数重み

\[
w_d=v_5(Q_d)+\sum_{p\in C_d}v_5(p+1)
\]

を置く。Div(u) が compatible なら

\[
X_b(u)=v_5(2^{bu}+1)+\sum_{p\in C(2^{bu}+1)}v_5(p+1)
=\sum_{d\mid u}w_d.
\]

B≥0 を整数とし、全 ordinary supply の合法性と X_b(u)≤B を同時に課す。違反には、**高々 max(2,B+1) 個の packet index の lcm** で既に発生する certificate がある。

ordinary 違反は前節の単体または pair。ordinary supply が合法で予算だけが超過する場合、正重み packet を足して初めて B を超えるまで選べば高々 B+1 個で十分である。選択 index の lcm を v とすると v | u。Div(v) は Div(u) の部分族なので合法であり、選んだ packet はすべて活性化される。追加の packet の重みも非負なので X_b(v)>B。実数 B なら floor(B)+1 に置き換える。

ここで rank は **選ぶ packet index の個数**にすぎない。各 packet の大きさ、最大 prime、descendant depth、整数因数分解や certificate の bit length を一様に抑えない。固定 budget で禁止 generator の個数が有限となるとも言えない。

固定した admissible D₅ と組み合わせるときは、C_d が D₅ と交わる packet を単体不適格にすれば、同じ ordinary-supply 記述が使える。ただし両 source の 2/5 収支、正確な X,Y、および H2 の追加指数条件はなお別に確認する必要がある。

## 5. どこで無限の odd-prime escape が残るか

### 5.1 一つの葉に帰属する無限個の packet

固定 b において distinct packet indices d,f の森が同じ葉を持つなら、二つを同時に活性化する lcm(d,f) は禁止される。したがって bounded-X の低葉反復から、不適合 pair の無限族が得られる場合がある。

しかしこれは個々の d または f を排除しない。組合せ的には、すべての distinct odd primes q,r の積 qr を禁止しても、各 single prime q は無限に残る。これは actual prime forests や H2 の反例ではなく、pairwise exclusions から個々の index の上界が出ないことの論理的な診断である。H18 はまさに across-solution attribution を別の未解決条件として残している。

### 5.2 固定した有限禁止リストは大きい新素因数を止めない

有限個の禁止 odd divisors F と、それらを避ける baseline u₀ を取る。F のどの要素も割らず、u₀ も割らない十分大きい奇素数 ℓ に対し、f | u₀ℓ なら ℓ∤f より f | u₀。したがって u₀ℓ も同じ有限リストを通る。

これは有限リスト自体の障壁である。新しい source factors の全子孫が固定された小さい core に必ず衝突する、という **全 ℓ に及ぶ新たな算術証明**の可能性まで否定しない。

同じ条件で ℓ>5 および ℓ が 2^(bu₀)+1 のすべての ordinary prime divisors より大きいとする。odd lifting より、旧 source prime p の付値は

\[
v_p(2^{bu_0\ell}+1)=v_p(2^{bu_0}+1)+v_p(\ell)
=v_p(2^{bu_0}+1)
\]

のままである。5 の付値も変化しない。一方、新しい ordinary source root p の half-order は bd、d | u₀ℓ。もし ℓ∤d なら d | u₀ で旧 source root となるので、ℓ | d。従って

\[
p\ge 2bd+1\ge2b\ell+1.
\]

これは **新しい根**の下界であり、新しい全子孫の下界ではない。大きい新 root からの descendants が旧 core に戻れば collision となり得る。その強制を一様に示せるかが本件の残る算術問題である。

### 5.3 先行上界との接続

H06 と後続 H18 は bounded X で Ω(u) を抑えるが、巨大な単一奇素数 q は許す。H16 は charged-root order の最大値 B_* を用いて a·b≤B_*² を示すが、B_* の上界を与えない。H17 は actual common upper host があれば finite を示すが、単に lcm 整数が存在することはその仮定にならない。

前回 source-path-dyadic-valuation の exact recurrence は k=v₂(a) を扱う。固定 k で増える half-order の odd part d について、今回の compatibility は必要な同時供給条件を正確に整理するが、全 source の合法性を保った unbounded d が存在しないとまだ証明していない。

## 6. 実際に次に要ること

採用できる新しい枠組みは、固定 b と固定 D₅ に対して、全 Div(u) の ordinary compatibility と packet weight を同時に表すことである。未証明の一様上界を置かずに前進するには、大きい odd prime index の新 packet が、既存の有限 core との衝突、内部重複、または残り transfer 以上の必須 charge のいずれかを **必ず** 生む全域算術が必要になる。

有限 root/path 探索、有限禁止 divisor list、同じ葉の across-solution reuse、その結果の pairwise lcm 禁制だけでは、この必然性を供給しない。これらを H2 の解決、平方分類の新しい包括的優先性、または一般有限性の証明として扱わない。

## 7. 主要原典への固定リンク

完全な19本の path/blob/URL は manifest を参照。本文で特に重要な原典は次のとおり。

- [H13 Exact support generation](https://github.com/miracleyacchi-lab/open-math-research/blob/5dae4e70c4ff0c6331cb6eec7156e09d9b58551f/Erdos1052/Research/legacy/erdos1052-even-e-source-successor-20261129/diagnostics/ERDOS1052_EXACT_SUPPORT_GENERATION_20261129.md), blob `0a33035fe56b191c6b335bdedb79251a4d282026`。
- [H14 Same-source successor collisions](https://github.com/miracleyacchi-lab/open-math-research/blob/5dae4e70c4ff0c6331cb6eec7156e09d9b58551f/Erdos1052/Research/legacy/erdos1052-a22-even-five-lean-20261129/diagnostics/ERDOS1052_H2_SOURCE_SUCCESSOR_COLLISIONS_20261129.md), blob `40ca79d9ef006720f161622483ddd30a809d4c5a`。
- [H02 Source-free prefix](https://github.com/miracleyacchi-lab/open-math-research/blob/5dae4e70c4ff0c6331cb6eec7156e09d9b58551f/Erdos1052/Reports/source-free-prefix-20261204/PROOF.md), blob `33b0141a20cfdea645809d1b871c14dcbb608fcb`。
- [H07 Divisor-chain cap](https://github.com/miracleyacchi-lab/open-math-research/blob/5dae4e70c4ff0c6331cb6eec7156e09d9b58551f/Erdos1052/Research/2026-12-02/divisor-chain-cap/README.md), blob `0f6d385ab24cdeae99ad3e9ad63dabec7de78088`。
- [H16 Charged-order quadratic](https://github.com/miracleyacchi-lab/open-math-research/blob/5dae4e70c4ff0c6331cb6eec7156e09d9b58551f/Erdos1052/Reports/charged-order-quadratic-20261205/PROOF.md), blob `d1078203b3ba69b27e8f7e42204b5361d77cb6a5`。
- [H17 Low-transfer cone](https://github.com/miracleyacchi-lab/open-math-research/blob/5dae4e70c4ff0c6331cb6eec7156e09d9b58551f/Erdos1052/Reports/low-transfer-cone-20261205/PROOF.md), blob `d6545b778e31142ecd292bb36a2eeafc1de96ceb`。
- [H18 Leaf-packet attribution](https://github.com/miracleyacchi-lab/open-math-research/blob/5dae4e70c4ff0c6331cb6eec7156e09d9b58551f/Erdos1052/Reports/leaf-packet-attribution-20261205/PROOF.md), blob `53a537a06ec0ec921fb040b76d4e6bf9c69db0f3`。

新規な repo 編集・公開はこの担当では行っていない。

## 8. 公開準備稿の最終 scope・原典監査

対象: `research/Erdos1052/Reports/odd-source-obstructions-20261206/PROOF.md`。2026-12-06、本文全体を読み、Theorems 3・5・6、参考文献、追加の local-path 節を点検した。追加の外部一次資料は取得していない。以下は未公開作業稿へのレビューであり、上記19原典の再実行や Lean の再検証を意味しない。

### 8.1 Theorems 3・5・6 の確認結果

**Theorem 3 — certificate support。** 数学的な主張は適切。背景 F と整数 B≥0 を固定し、ordinary-admissibility / F 回避 / X≤B の三条件のいずれかが破れる場合を扱っている。ordinary 違反の singleton / pair と、compatible packet 群の正整数 weight による B+1 個の部分族を分けており、選択 index の lcm の全奇数倍へ伝播する証明は通る。rank は packet 個数だけで、index、素数ラベル、depth、証明書の bit length を抑えないことも明記されている。B=0 の場合も正 weight 一個で足り、非空 certificate の扱いに問題はない。背景 F 接触だけによる失敗は source 単体の oversupply と区別する必要があり、その文言修正を確認した。

**Theorem 5 — fixed finite sieve。** 正しい。有限禁止 odd-divisor list を通る u₀ に対し、そのリストに現れる素因数を避ける新素数 ℓ は u₀ℓ でも各禁止 divisor を避ける。これは有限リストだけを通過する主張であり、ordinary closure、予算、(E)、H2 の充足を主張していない。任意有限 congruence 系を保つ ℓ≡1 mod M の optional strengthening も Dirichlet の通常の適用である。保存済みの厳密な H2 定義を今回読み直し、a に課された mod 6,10,14 および 2^(r+1), r≤32 の全条件に

\[
M=\operatorname{lcm}(6,10,14,2^{33})=105\cdot2^{33}
\]

が十分であることを確認した。e を固定すればその数値フィルターも変わらない。ただし n や source の存在を構成する議論ではない。

**Theorem 6 — moving-root necessity。** 正しい。旧 source が admissible、背景と disjoint、X₀≤B という前提の下で、ℓ>5 かつ旧 ordinary roots より大きいことが、旧 source の全付値と direct 5 付値を保つ。新 source quotient は奇数>1で、旧 source primes と5に互いに素なので、新 ordinary root が必ず一つ以上ある。各新 root の half-order n(p)=bd は ℓ | d を満たすため p≥2bℓ+1。新たな ordinary failure は新 root またはそれに強制された row に由来し、ordinary capacity が通る場合の budget 増大も新 root component の charge に由来する。したがって違反証明書の root を固定有限集合だけに保つことはできない。ただし違反が全大指数で存在することは示さない。

この下界を「全新子孫」に広げず、大きい新 root が小さい旧 core に戻って排除される可能性を明示していることを確認した。distinct ℓ の新 root sets は disjoint でも descendants は重なり得るという末尾は、H18 の跨解 attribution の境界と一致する。

### 8.2 指摘後に確認した scope・証明文の修正

- Eq.(9) の G は「すべての witness の lcm を含む集合」ではなく、**すべての witness の lcm の集合そのもの**に修正された。余分な generator を任意に追加して exact equality を壊す余地は除かれた。
- Theorem 3 の F 接触を含むケースは、**ordinary compatibility fails, possibly with F** と修正された。source 自体の oversupply と F との不適合を混同しない。
- LTE の説明で不要な x の奇数条件を取り除く修正を確認した。実際の適用 x=2^n は偶数であるが、必要なのは p が奇素数、p | x+1、t が正奇数という条件である。
- Theorem 4 の background 版は **F との compatibility も要求する場合**という条件を明記した。
- Theorem 6 の direct v₅ の不変性は、旧付値が0の場合も Eq.(15) と ℓ≠5 で扱うよう修正された。

これらを反映した Theorems 3・5・6 について、残る数学的誤りはこの監査では見つからなかった。これは H2 や全原典を形式検証したという意味ではない。

### 8.3 Local path の X≥6 と no-carry 条件

§7 の保持候補 a*=2173610 に対する X≥6 は、**一般の (E) への完成に必要な局所下界**である。H2 の新しい下界改善とはしない。H07 は既に以前の計算による X≥20 を記録しているが、今回それを再実行していない。H07 の R₂(X)=2 ⇒ gcd(a/2,165)=1 も既出として保持する。

初稿では R₂(X)=2 の排除から R₂(X)≥3 を導く際に、R₂(X)≥2 の別入力が省略されていた。root はこれを、今回の local abundance の **直接の帰結**で閉じる追記を用意した。その推論を独立に確認した。

\[
F_{\rm known}=\frac{838860800}{534708101},\qquad
F_{\rm known}-\frac{25}{16}
=\frac{54070275}{8555329616}>0.
\]

この差は標準 Python の厳密 Fraction 計算でも再確認した。一般 (E) の completion には T_X>F_known、X≥4 が必要なので

\[
1<\frac{16}{25}T_X
=\frac{5^{X-2}}{2^{Y-4}}<\frac{32}{25}<2.
\]

従って floor(log₂(5^(X−2)))=Y−4 で、正の三部分 (1,1,X−2) が floor 和 2+2+(Y−4)=Y を満たす。ゆえにこの候補では一般 (E) の段階で R₂(X)≥3 が従い、R₂≥2 を外から輸入する必要はない。これは依然 X の上界でも、候補 source の完全な適格性判定でもない。

### 8.4 参考文献と新規性の文言

DeBoer の正式題名、1993年秋・9(9)・601–606、および 3²×squarefree odd remainder の分類範囲は、前回取得した出版元原誌による本担当の監査と一致する。これを任意 5^e の分類として用いていない。

Hargrave の長い題名は Zenodo record の題名、PDF の表題は短い “Unitary perfect numbers with nearly squarefree odd part” である。paper v2 / bundle v6 と record 24734755、公開日2026-12-02の対応は保存済み metadata と照合した。PDF 自体の日付は December 1, 2026 だが、現在の reference は record 日付を指定しており矛盾しない。fixed-w の五進側有限列挙、compactness、source-root limit、prime-chain 結果を既出とし、Lean を独立再実行していないという限定も適切。

Graham の 43→11→3 の具体例の頁帰属について、本担当は今回 PDF を再取得していない。root は今回の[一次 PDF](https://www.fq.math.ca/Scanned/27-4/graham.pdf)全文取得で p.318 に該当箇所を確認したと報告している。従って、この頁帰属の最終根拠は root が確認した一次誌面であり、本担当独立の今回再読と称さない。Graham の源・子孫衝突の先行性を明記する現在の文言は適切。

本文は fixed-dyadic packet criterion、certificate support bound、finite-sieve boundary を、既存の supply 原理の整理として提示している。全先行研究の不存在、worldwide priority、全 source index の上界、fixed-X binary finiteness を主張していない。この新規性の範囲を維持する。
