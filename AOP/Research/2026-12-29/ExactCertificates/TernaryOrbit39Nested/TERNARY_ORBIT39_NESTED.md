# 39 ternary factors：入れ子orbitの一般補題・実第2段

全AOP、39因子のcritical floor/ceil全閉鎖、既知AOP Thm5.2の改善を主張しない。以前のorbit39証明の物理rank再接続を、任意深さの入れ子位相orbitに拡張する。

## 一般定理
Rは旧座標＋位相アンカーの真残余商。B₀⊇...⊇B_d⊂ker L̄⊂Qを有限線形部分空間とし、QからGへの同じ線形sectionを使う。第j世代の実prototype p_{j,a}にB_jの全位相orbitを置く。Kの物理translation Tは位相D_bとroot of unityのscalarを除いて可換。全世代orbitの接空間和はB_dに不変。そのχ固有空間への射影は全接空間和の直和成分。B_j⊇B_dの場合、旧世代寄与はさらにB_j-character別に分解できる。

一つのχで実prototypeの物理座標からrank≥rの非零minorが見つかった場合、KとQの非退化pairingによってTを選び他χへ送る。ここで**旧固定prototypeがTで不変とは仮定しない**。全世代のprototypeを同時に動かせばTによる点集合は同じ許容パラメータ空間（orbit点リスト）の別の値である。旧全B_j-orbitも新orbitも、共通Tで全点を動かす。よって各χでrank≥rの非零minorが同じ全世代の物理変数環に存在する。有限個の非零多項式の積はdomainでは非零であり、同じ一組のprototypeで全χを同時達成する。従って実親のrank増分は少なくとも|B_d|r。途中の旧世代rank条件も同じ積に含められる。この補題は任意の有限深さに成立する。各世代の増分minorそのものの存在は別途証明が必要。

## 39因子の第2世代
前m4,k39,D79,N=3^39、旧アンカーs₀=3^35+2·3^31、残余S=4·3^31を使用。自由35-trit座標y、前回固定8×35のJでB=ker J(dim27)。B'=ker[J;E](dim24)とし、Eは添付の新固定3×35行列。追加全rank11をGF3で検査。B'自明characterの物理領域は y=Jᵀ w+Eᵀ α、w∈F₃⁸、α∈F₃³。27のαはB-characterのうちB'に自明なものを区別する。各αの物理二cosetは各6561点、残余324行。各実full pointの物理微分79列を前回と同じくexactに計算する。

各αの旧4prototypeの324×316行列は全316列独立。27block全てで8532個のpivotを記録し独立再検査。旧B-orbitのcharacter直和により残る次元は27×8=216。三つの新prototypeは同じ実39因子を固定整数で指定し、各αの実物理微分を同一新点で評価。旧316列を消去するときのrow operationを新237列にも同時適用し最下8行を取得。27blockを縦に合成した216×237がB'自明characterの真残余行列。旧blockごとに新点を選び直していない。

前2新prototypeの158×158 minor det=6 mod7、3新prototypeの216×216 minor det=1 mod7。旧27blockの全pivot＋新2minorの固定順リプレイでPASS (15.27秒)。整数演算のみ、factor積をmod7ごとに縮約。元3^39密Jacobianやmerged8748行密行列は作らず、各324×553ブロックと最終216×237のみ保持。

標数lift：自明characterの物理選択と未正規化Fourier entryはℤ[ζ₃]上にありζ₃↦2 mod7。旧全pivotと新minorはmod7非零なので、複素数でも同じ有理式が非零（row operationの分母はGF7で非零）。§1により全χで同時物理prototype rank達成。

結論：s₀+4·3^27+2·3^24=51297959140580511点ではrank=N−58·3^24=4052538772105860369=79s、s₀+4·3^27+3·3^24=51298241570116992点ではrankN。前1世代境界を27倍細分した。真 critical floor=51298166493911091、ceil=51298166493911092は未到達。さらに入れ子を増やすと古いblock数が指数増加し、現時点でそれを抑制する一様証明はない。

## 再現
前回の検証済み `ternary_orbit39.json` が必要。新データは分割2ファイルを文字通り続けて連結：
```
cat ternary_orbit39_nested.json.part1 ternary_orbit39_nested.json.part2 > ternary_orbit39_nested.json
python3 verify_ternary_orbit39_nested.py ternary_orbit39.json ternary_orbit39_nested.json
```
SHA256は以下（元の連結JSONに対するハッシュ）。生成コード、全固定pivot、実行ログ同梱。Lean/H3作業なし。
```
a070109df54309741284cac521b02c1bd74cda2be9c5f973a8816528c4c05224  verify_ternary_orbit39_nested.py
bd54a7dfbb352b156b31ac60b9d5f5a4313c1d938592640b8fb39c08f2cf5026  generate_ternary_orbit39_nested.py
c46a3920a8376114b2ffebfcc1a9dd4409dc7151c590ad837c4b94cdfec3ddd4  ternary_orbit39_nested.json
8b4086b0c546ac503d66491fa19162bd07a12e2eca2b571a71e8b9547c49183c  ternary_orbit39_nested.log
```
