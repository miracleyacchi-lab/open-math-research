# P21 の残存判定と HIGHER 整数化

基準: RectangularH3.Backwards107.official_after_a17_next5_2018 :
H3Exact ↔ Ends scopeAfterA17Next52018。P21は、HIGHER広幅平方根枝、
旧Case3a高欠損、HIGHER静的 t=0 全許容枠、A17第五追加群 b=58,59,60を
順に消費したもの。後続候補はこのP21を起点とし、未検証の候補を切らない。

## 数式

l=L(a,b), e=deficit(a,b,c), f=e-l、すべて Nat とする。
既存入口の l<e、e≤2l、e<c を保持。これらと Strict から l>0、
f>0、c-l>0。rational inequality の積の分母を払って得るのは
u ≤ k·v、u=e·(c·l+f·(c-l))、v=f·l·(c-l)。元の不等号の向きは不変。

n=k-3, B=b-k を代入した k の閉区間は次の通り。

  low  = max(3, b-floor(e/2), ceil(u/v))
  high = min(floor((a+2)/2), floor(b/4), b-ceil(e/3), floor((2l-1-e)/2)).

負数を暗黙に持ち込まない。引算は Nat。上限に負の算術条件が
生じるケースでは 0 に切り捨てられるが、low≥3 のため誤合格しない。
唯一の残りは product budget
(a-1)k ≤ (a-(3+2(k-3))) floor((b-k)/3)。
左辺は非減少で右辺は非増加なので、区間が非空かつ最小点で成立する
ことと、どこかの k が全条件を満たすことは同値。全k再検査不要。

## 残存判定の読み方

P19 = afterHit scopeAfterHigherWideSqrt1828 sharedSpineCase3aHighHit0848。
p21IntegerResidual2123 は

  Strict ∧ P19 ∧ Cap full ∧ ¬higherStaticIntegerHit2123 ∧ ¬wingA17Next5Hit2018

である。継承される古い全 cut は P19 内にそのまま残る。Cap full は
旧 full 域での同一階数連続区間の右端であり、「後の cut の穴を最終右端と
みなす」条件ではない。c+1 < Upper a b の場合は元の全域における次の階数の
差を保存する。c+1 = Upper の境界では定義通り別条件を追加しない。
Cap full は各 Scope に対する後発 Cap を含意する。

この変換自体で新規形式を公式除外しない。P21の未証明義務は、この正確な
前提を満たす各入力の Goal=GridSpan(a,b,c,expected)。三固定端点の既存
P21生存証拠は A17Next5FixedScope2018（BAND 13,13,95;135、D8
13,38,375;437、G29 25,47,75;608）。第19:20期の13枝の幾何入口と
同じ Strict・Coverage 分割を各枝に重ねる。新判定は枝の未供給幾何の代用
ではない。対象外のt>0等を同じ算術により除外済みと数えない。

## P22 との実接続

受理後の P22 = afterHit P21 wingA17Next6Hit2018 を実際に import した。
(a=17 ∧ 61≤b≤63 ∧ c=b+18) の non-hit を残存判定に追加した
p22_strict_scope_cap_integer_iff_2123 と、
official_p22_integer_residual_iff_2123 を Strict と独立Kで受理。
元の P21 の同値も保持する。この算術変換は P22 を更に切断しない。
