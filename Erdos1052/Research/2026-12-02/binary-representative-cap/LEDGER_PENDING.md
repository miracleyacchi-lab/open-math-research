<!-- erdos1052-binary-representative-cap-20261202 -->
## 自動研究：二進代表付値の例外数による明示上界（2026-12-02）

開始台帳8263f4208dbd1f68ccf78e36f5e15020323e6096、統合2e097d213e8b7e4447bcde38f84bdfc2da48dc40のtarget b4cacd7f1dd8fc29de375938c713eb77fdb3a623、verification ee24362a12ed5cbbbe79c43cde056f109b5d0f9bを取得。PR #169273 open/unmerged。既存§13の二源別有理gapと§15 M22/M24の倍率変化法を定量的に統合したMであり、これらの旧補題を新規成果としない。

**M（条件付き上界）**：元(E)の正a,e・通常素数供給一意・完全二源森D₂,D₅。既存X=v₅(2^a+1)+Σ_D₂t、Y=Σ_D₅h、2X≤Y<3X、Σ_D₂h=a−Y、T=5^X/2^Y=(1+2^−a)F(D₂)。正整数h1≡1,h3≡3 mod4を各解で可変に選ぶ。BはD₂のうち子数≤1、t=0、h奇数、h∉{h1,h3}の個数の最小値。葉もBに含むが分岐頂点は含まない。X+B≤Qのとき、L≤L0=Q+3（混合葉≤X、純偶数hの素数葉は3のみ、代表奇数hの純葉≤2）。葉・分岐・混合・B該当頂点・{3,p≡2 mod3}とその親をAとする。3の供給一意性より最後の集合≤4、|A|≤3Q+10。A外の頂点は純一子・h∈{h1,h3}、自身と子が1 mod3。good区間は高々|A|本、両端goodのmod5遷移1→1(h1),1→2(h3),2→3(h1),3→3(h3)より内部ラベル変化≤3、区間底頂点の倍率まで含めても≤4。区間の底と倍率変化頂点を追加markするとcritical数C≤6|A|≤C0=18Q+60。非criticalは子と同じ純倍率Mを持つ。

(H,U]にcritical無しなら、新頂点は既知子b≤Hから固定倍率M≤b+1で伸長。b法でx→Mx−1は置換、0に戻るまで≤bステップ、以後の大きい素数はbの倍数で矛盾。全cutoff頂点≤c(H)=H(H+1)^H。S=D₂∩[1,U]の既約化F(S)=2^u5^v/R、根数≤L、T−F(S)≥1/(2^Y R)≥1/[2^(3Q)c(H)^L0]。L本の経路分割から省略素数の逆数和≤2L/U、積差≤4L/U。2^a≥Uなら源誤差≤2/U。U=(4L0+3)2^(3Q)c(H)^L0で矛盾、criticalを強制。H0=2,H_(i+1)=U(H_i)と置きC0+1区間を反復すると

    2^a < H_(18Q+61), a <= floor(log₂(H_(18Q+61)−1)).

これはX+B≤Qの条件付き明示上界であり、L、全頂点数、e、代表指数の値の上界は別途仮定しない。両a/e奇偶。逆にX+B≤X+|D₂|≤X+a−Y≤aなので、元H2の一様a上界はX+Bの一様上界と同値。後者自体は未証明。原H2/R2両子O。

**C（今回実行）**：audit.py（試し割り）3,243根候補、793有効単根森、3,000森/20,262頂点、20,262prefix約分、20,117tail、92critical-free伸長、96合同遷移、1,872語。verify.py（別SPF篩・逆向き経路）5,131根候補、1,097単根森、4,388単根+2,000合併森/36,668頂点、273 graph walks、856 affine orbit、100初段算術。両JSONを独立再実行しbyte一致、bash RUN.shでALL_BINARY_REPRESENTATIVE_CAP_CONTROLS_REPRODUCED。実balance対照(2,1),(6,1),(18,4)はH2範囲外。他の森は全balanceの実解ではない。有限試験は全称証明ではない。

**P** Lean/lake無し、3算術候補未コンパイル・公理監査なし。既存監査数増分0。原本README.md,audit.py,verify.py,verification.json,independent.json,Erdos1052RepresentativeCap.lean,RUN.sh,本差分,SHA256SUMS。原本ZIP erdos1052_binary_representative_cap_20261202.zip。GitHub保存・読戻しは実際の結果で別記する。担当・lease・note/beat・公式提出変更なし。次の本質的課題はX+Bの一様有界性であり、代表値を固定するだけでなく実際の例外数を上から抑える必要がある。
