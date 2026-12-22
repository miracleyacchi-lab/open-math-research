# P37 全域監査差分（1300）

基準 2070fac8ccb233d84bc01609b6283b2de4157375。現行
RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
H3Exact ↔ Ends scopeAfterG29D2425660203。
13葉は Coverage.lean の Piece a b c (deficit a b c)。葉は重なる。各行には
Strict a b c ∧ scopeAfterG29D2425660203 a b c ∧ Cap scopeAfterG29D2425660203 a b c
を共通に付け、各対象の元 GridSpan を供給する。次点 c+1 におけるScope
を使うCapと、afterHit 内に保存された祖先Capをどちらも捨てない。
別の配置を仮定する証明や未受理経路を全称閉鎖として記録しない。

|旧葉|正確な追加条件|確認済み境界と未完入力|
|---|---|---|
|firstAxes|a≤12|原a=4の8.1/6.15、5–11の8.8、12の8.4。SIX_ONEやArchive等の既受理範囲だけ除く。E=L+2の端点証人は既受理、公式P38未接続。他の欠損層は閉じていない。|
|largeFirst|48≤a|3500≤a又は100a≤bの8.15、20000≤bの8.17、残る内側の短い第三辺／中央8.22／8.21 I。全域を外側としない。|
|smallWide|13≤a≤24、65≤b|8.4の幅とc/Eによる枝。今回のG9候補がこの葉に入るが完全P37生存未済。中央X.2直接枠(a≥25)と別。|
|early|c≤L+4|c≤LとL<c≤L+4を区別。7.32(1)だけではa≥25まで覆わない。|
|smallDeficit|E≤3b|Case3a/HIGHERの既受理部分を維持。E=L+2だけではない。偶数純広G9範囲はE>4Lなので不交差。|
|smallLower|13≤a≤24、b≤64、L+5≤c、c+6≤2L|8.4→7.32(2)/S。Sの既存紙面証人の実配置とLean消費は別。|
|smallUpper34|13≤a≤24、b≤34、2L≤c+5、3b<E|7.27/7.32(2)/Sの上側実消費。|
|smallUpper35|13≤a≤24、35≤b≤64、2L≤c+5、3b<E|同じ上側分岐だが別有限幅域。|
|outer|25≤a≤47、400a≤b|紙面8.15幅条件内。既存の全域無条件Lean証人は未確認。|
|braid|25≤a≤47、4a≤b<400a、L+5≤c≤L+b|b≥100aの外側と内側8.22/8.21 Iを分離。|
|projective|25≤a≤47、4a≤b、L+b<c|外側と内側を分離。内側に中央末尾と上側の両方。|
|centered|25≤a≤47、b<4a、L+5≤c、c+6≤2L|X.2物理／X.3–4有限被覆。箱成功を全点の前提にしない。旧証人の追加候補も別閉包。|
|upper47|25≤a≤47、b<4a、2L≤c+5|8.21 I。X.2やX.4に移さない。|

## 個別の旧証人と継承
- Centered七点 (25,26,80), (41,43,138), (41,58,166), (41,77,199),
  (42,55,161), (42,73,193), (42,74,196) は祖先 centeredSevenPairedHit0115。
  1237選択表に名が見えなくても、Case3aRootReduction0848より下の原入口が未完だからであり、
  P37除外が落ちているわけではない。A16 Second0734／Fifth0828原本文がこのHit、
  allPencilSpareHit0243、allBoundaryMatchingHit0702を明示展開するので新規に数えない。
- CenteredPaired157Actual.lean の (25,76,157;1166) は七点外の原サイズ証人候補。
  L=99,b<4a,c−L=58,c+6≤2L、次点の期待階数1169なのでrank break。
  しかし CenteredLiteralPlanBands 以下に手元でオブジェクト未確認のsource-only
  Centeredモジュールが52件あり、末端を実消費できていない。証人ソースの場所は
  DurableReplay160/PhysicalContinuation02/CENTERED/centered-singleton-restore-and-run.tar.gz
  (Git blob f8a489ae2ab146c37d9a5a28079547984c6f7c8c) 内 base/CenteredPaired157Actual.lean。
  P37生存も未確認。原オブジェクト回収時の検討候補で、今回の新受理ではない。
- 7.32/SのB候補は1140紙面ledger(B/C/D/H/J/N/U)と照合。例えば(9,37,45;169)は
  J.log seed2。P37生存、決定論的有限体階数、元標点GridSpanを別々に要する。
- (4,27,72;77) だけは受理済み p37_second_remaining_0203 がP37の正確な
  生存を与える。X.2にも今回の G9 にも入らず、既受理の固定証人をP38で消費する。
  firstAxes全域閉鎖とは異なる。

## G9の算術整理と候補
R=u+(t−q)+vt、c=u+1+v、1≤q≤t−2をR−c=(t−q−1)+(t−1)vに戻す。
v=(R−c)/(t−1)、q=t−1−((R−c)%(t−1))、u=c−1−v。逆向きには
c≤R、v+1≤c、剰余が正であることも検査し、Nat切捨て前の等式を保つ。
4t≤Lでt(L−t+1)は狭義単調。偶数純広Hitはa≥13且つE>4L。
firstAxes/smallDeficitの他、HIGHER sqrtの4E<5L、HIGHER staticのE≤2L、
Case3aの2E≤3bとも算術的に分離する。公式Scope所属を意味しない。
(13,351,409;2421)では(t,q,u,v)=(6,3,6,402), L=362,E=2142、
c−L=47とt_eq=6は別。次点期待階数2424との違いにより任意のScopeでCap。
旧7.32の(1)–(3)の幅外で、(4)は702≤42090ゆえ失敗。
この点の全先祖を消費したP37生存は未確認。

この表と候補は新しい公式除外を申告しない。Lean受理票はソースと別に照合する。

## V24原文の再照合
V24 PDF SHA-256 62cc2b8926c81905e6f73a6e9d20e2b5d079504a39cccad86a96ef0c82669cad。
主定理9.4（p.504）、定理8.1（p.316）、外側定理8.15（§8.80 p.428から）、
定理8.17（§8.90 p.445から）を直接照合。特に「定理8.15」「定理8.17」
はそれぞれ同じ番号の節§8.15/§8.17とは別である。定理8.15をouter全体の
短絡にするには、既存の低欠損点だけでなく、原論文の 1≤c−L≤4 の短い枝、
5≤c−L≤L−6 のクォータと無条件実割当て、高側 c−L≥L−5 の実商列を
元標点上で消費する必要がある。例えば balancedQuotaHit2232 と
adaptiveBalancedQuotaHit2258 はいずれも
a*(7*b+9)≤14R かつ 4R<a*(2*b+3) と点ごとの条件を持つので、
25≤a≤47, 400a≤b だけから両者を適用できない。
同様に長方形側の上側8.21 I／中央8.22（§8.117）は独立。
