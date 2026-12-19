# OUTER：四所有者の近側・遠側との境界

本資料は長方形H3・第4版の非圧縮単体引継ぎです。

## 外部AI向け仕様 O — 長方形H3 outer：正式な分岐と近接小帯の入口

Repo pin: https://github.com/miracleyacchi-lab/open-math-research/tree/d367950139538e540e52769a5f49dd9bf3ef0db7 。Lean 4.33.1、mathlib 0df444a360eaa60ab8c11dca51a86af692955474。相対パスは Friedland/Workstreams/RECT-H3 基準。

## 目標・分岐

Strict a b c は 4≤a≤b<c<(a−1)(b−1)。L=a+b−2、R=ceil(abc/(L+c))、E=ab−R、t=c−L。GridSpan a b c R は x,y,z を Fin(2abc+1) に先決し、任意の複素tensorに対して u,v,w から ∑(u⊗y⊗z+x⊗v⊗z+x⊗y⊗w) を与える。根 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3 の境界・順位・量化を変えない。

    PaperInputs.outer : ∀ {a b c : ℕ}, Strict a b c →
      25 ≤ a → a ≤ 47 → 400*a ≤ b → SpanAt a b c
    PaperRows.outer : ∀ {a b c}, Late P a b c →
      25 ≤ a → a ≤ 47 → 400*a ≤ b → Goal a b c

Goal は GridSpan a b c (expected a b c)。Late は Need P（strict、active、Cap、第三ギャップ残域）に 13≤a、L+5≤c、3b<E を加える。完全な PaperInputs.outer を主張する場合、Late の条件を外す既存early・smallDeficitの正しい終端が別に必要。

t≥5では3t≤b（近側）とb≤3t（遠側）が全被覆、等号は双方。先に c≥L+5 を得ず Nat の c−L を整数差扱いしない。outer の b≥400a は固定。projective/braid の 4a≤b<400a や大軸 OUTER-TAIL の q′≥150 は流用しない。

## 元の実幾何

- [TWENTYFIVE fixed reference](https://github.com/miracleyacchi-lab/open-math-research/blob/fc29f194675232a073a87817aef5ecbf99bffc40/Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/PROOF.md) の当該外幅は 2026-12-16/seven-eight-closure/{LINEAR_NEAR,LINEAR_MIXED}.md へ。近側 t=5..29 は多サイズowner word・2段整数transport・actual isolated groups/path、t≥30 はbalanced wordのcentered allocation・private-coordinate rank・共通open。各成分のgeneric配置を独立に選んでそのまま合併しない。
- 近側の四所有者 [NEAR_DIAGONAL.md](https://github.com/miracleyacchi-lab/open-math-research/blob/72f08c7bb48c600aeeb26a8b768d110bcc00f6b8/Friedland/Workstreams/RECT-H3/2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md)。m=floor((2b+t)/4)、y=(2b+t) mod 4、h=ceil(ay/4)、D=2m−b、u_i=floor((i+1)h/a)−floor(ih/a)、M_i=m+u_i。毎4項のu和がy以上。full先i+1とpartial先i+3を分け、d_i=D+u_i+u_(i+1)。g=i+3 で u=u_(i+2),v=u_(i+3) として残余
    x=m(D+y−u−v)−(D+v)(D+y+a−2−u−v)−h+u+v .
  D≥1なら max(0,x)≤M_i d_i、receiverの K_g=b−M_g、M_i−K_g≥d_i−1、M_i>K_g。source が呼ぶ G49A/G51A/D/G52A の実列・共通openを監査する。PacketPrimary.cyclic_primary は full先とpartial先が i+1,i+2 なので四所有者の代用不可。
- 遠側 LINEAR_MIXED は近側receiverの延長ではなく、generic defect を仮定し exact contact・nodal/ordered-pivot・mixed growth で矛盾を出す。(5) を使う §3 は MIXED_GROWTH §4 の long selection → OLD_CODE_GROWTH §1 の実contact direction。訂正版 stationary Fourier の範囲を照合し、a≥48限定の置換を小軸へ入れない。論文上の引用閉鎖と Lean 状態を分ける。
- d3679501の 2026-12-16/seven-eight-closure/linear_mixed.py を python3 で独立再生して PASS 5709 ratio intervals を確認（SHA256 14d2eb059dec596934988673fce363004480ef6b2575e43229da6677efe3b0c6）。全幅に通じる有理境界テストであり、実rank・Lean全域証明ではない。

## 独立して実行できる小課題 O1 — t=5〜8 の exact rounding と実列

最初の出力（open scoped Nat）:
    theorem outer_near5_8_rounding {a b c t : ℕ}
        (hs : Strict a b c) (ha : a ≤ 47) (hb : 400*a ≤ b)
        (htc : c = L a b+t) (ht₁ : 5 ≤ t) (ht₂ : t ≤ 8) :
        expected a b c = (a*(2*b+t)) ⌈/⌉ 4 := ...

再使用する正確な型:
    RectangularH3.FourOwner.critical_rounding {a b c t : ℕ}
      (h : Strict a b c) (ht : c = L a b+t) (htp : 0<t)
      (hw : (a*t-1)*(2*a-4+t)<2*b) :
      expected a b c = (a*(2*b+t)) ⌈/⌉ 4
ソース: 2026-12-16/paper/LeanWave10/Near/FourOwnerRounding.lean、SHA256 f2fd8f19ef9f84ae1f0c3a15e5e43fc2c874393491974e8ce7f24e328b60fad3。Nat.mul_le_mul で a*t−1≤8a、2a−4+t≤98 を掛け、(a*t−1)(2a−4+t)≤784a<800a≤2b。a>0 は Strict。b≥3t+8 と、y≤3、4m+y=2b+t から 2m≥b+1 (D≥1) も即座。counts_exact、slots_at_critical と照合する。この算術の合格をGridSpanと呼ばない。

次の物理目標:
    theorem outer_near5_8_grid {a b c t : ℕ}
        (hs : Strict a b c) (ha₁ : 25 ≤ a) (ha₂ : a ≤ 47)
        (hb : 400*a ≤ b) (htc : c=L a b+t) (ht₁ : 5≤t) (ht₂ : t≤8) :
        GridSpan a b c (expected a b c)

既存接続（namespace RectangularH3.PaperOuter44.Receiver）:
- LeanWave85/OuterNearReceiverFrame59.lean の corrected_onto_iff_on_frame は AP=0 と ker A の全張成を与えたとき、{A x=0, B x=y} ↔ surj((B*P).mulVec)。
- 同 corrected_onto_of_no_relation は A,A1 : Matrix O J F, D : Matrix R J F, u : Matrix R O F, P : Matrix J K F, AP=0 と ∀w, vecMul w ((D−u*A1)*P)=0 → w=0 を要求して、∀y,∃x, A.mulVec x=0 ∧ (D−u*A1).mulVec x=y。このtestを結論と取り違えない。
- LeanWave83/OuterNearReceiverPivots57.lean の lift_owner_quotient_pivots は、同じ正規化行列 [A0+X A1;D−u A1] の X=0 で owner/quotient 両block非零で右上0を与え、原行 [A0+X A1;uA0+X D] のある非零点で非零det。二つの別基点の行列を渡してはいけない。
- OuterActualKernelFrame の ownerKernelFrame_exact は実評価済み A の全kernel basisと AP=0（使用できる版が配布されている場合のみ、SHA256 56fbcd803dd4134db6601c4436493c9332f5d201f00fc2bf30694e31568902cd）。これも限定局所結果であり、全receiverでtestを置けるとは主張していない。

返却: 最小ファイル、定理型、SHA256、strict/独立カーネルログ、print axioms。標準3公理のみ、native_decide / sorry/admit / 新公理禁止。元定理・境界変更なし。O1の合格はb≥400a全長軸やouter全域の合格ではない。実列が足りない場合は、どのowner列・quotient行・同一点条件が未証明かを具体的に返す。


## 数学・前提の供給元

### paper/Integrated/Axes25To47/DISPATCH.ja.md

```markdown
# 中第一軸帯の統合補証（主定理の第8–12行）

本節は固定統合稿 406860f の TWENTYFIVE と補証集 27e4edf を用いる。
\(25\le a\le47,\ a\le b<c<(a-1)(b-1)\)、\(L=a+b-2\)、
\(t=c-L\)、\(R=\lceil abc/(L+c)\rceil\)、純算術量 \(E=ab-R=\lfloor abL/(L+c)\rfloor\)
とする。主定理の先行出口を適用済みなので \(t\ge5,\ E>3b\)。
結論は、\(R\) 本の実際の積標点の接行列が行階数 \(abc\) を持つこと。
以下の閉区間の境界は先着順で一度だけ処理する。

|主行|追加条件|使用する分岐|
|---|---|---|
|8|\(b\ge400a\)|\(3t\le b\) は HALL_WINDOW、残りは修正版 LINEAR_MIXED。|
|9|\(4a\le b<400a,\ t\le b\)|BRAID_WINDOW。|
|10|\(4a\le b<400a,\ t>b\)|PROJECTIVE_COVER。|
|11|\(a\le b<4a,\ t\le L-6\)|NARROW_WINDOW と CENTERED。|
|12|\(a\le b<4a,\ t\ge L-5\)|UPPER47。|

この表は整数の完全分割である。行9・11では \(t<L\) なので
\(E\ge\lfloor ab/3\rfloor\ge 8b>3b\)。行8・10・12では先行の
\(E\le3b\) 出口を省かない。元の集成では第8行を七・八軸集成の
外幅節に依存させていたが、軸7・8専用の有限証明、LINEAR_NEAR は
ここでは不要。HALL_WINDOW は \(a\ge25,b\ge4a,t\ge5\) で \(3t\le b\)
だけで適用できるからである。端点 \(3t=b\) は必ずこの方に入れる。

## 第8行：外幅と古いコードの最小依存

残余 \(3t>b\) では LINEAR_MIXED の \((1)\) を幅下限 \(b_0=400a\)
で満たす。\(Q=E/L\) とする。\(40\le a\le47,\ Q\le a/4\) なら
\(b\ge a^2\)、\(a\ge26\) なので FOLDED_CROSSES の一様結論を使う。
これは共有セルのまま作った真正な放射商を使う結論で、旧稿の
単なる一般位置の仮定ではない。同補証集 FOLDED-CRITERION を参照。
ここで \(E>3b\) だから、その節の小さい出口 \(Q<1.25\) は不要。
残りは次の二つである。

- \(25\le a\le39\): \(Y=E/b>3\)。LINEAR_MIXED §§2.1,3 の
  \(l<Y\le h\) 半整数区間で、単一非対称節点群の \((5)\) が
  実接触次元 \(m\) に上界 \(W\) を与え、\(H\le Zm\) へつなぐ。
  \(Z=h+3(1+(a-2)/b_0)\)、\(H_0=ZW\)、
  \(\rho=\lfloor b_0/2-H_0\rfloor>0\) を用いると
  \(H+\rho\le\lfloor b/2\rfloor\)、
  \(R-H-\rho\ge (a-h)b-b_0/2\ge\max(b,2\rho)\)。
  この時だけ同稿 \((9)\) の長選択から
  MIXED_GROWTH §4 → OLD_CODE_GROWTH §1 →
  STATIONARY_FOURIER の本物の第一速度が必要になる。
  このリンクを [訂正補証](STATIONARY-25-47.ja.md) で覆う。
  固定稿の区間端評価は各半直線 \(b\ge b_0\) の全幅に及ぶ。
- \(40\le a\le47,\ Q>a/4\): 同稿 §§2.2,3 の整数区間で五節点群から
  \((8)\) の \(W\) を得る。\(\rho=\lceil(a-Z)m\rceil\)、
  \(Z<a,\ W\le b_0-a\) とすると \(H+\rho\le am\)。
  \(\lceil(H+\rho)/a\rceil\le m\le b-a\) が TORUS §1.1 の
  真の短選択を許し、\(N=R-a\ge N_0\ge 2\rho_0\ge2\rho\)。
  同稿 \((10)\) の有理比較が MIXED_GROWTH の \((M)\) と矛盾する。
  この選択は「先頭 \(a\) 個の標点に複数方向」であり、
  長選択の第一速度非零を仮定しない。

両枝で一般配置の欠損を仮定して得た必要条件が矛盾する。
記号 \(Z\) はこの段落では数値上界であり、接触旗の消滅空間ではない。
同じコードの全5,709区間（第一軸7–239の集計）は固定比較ログと再一致
（このうち本分岐で使うのは25–47）。これは秩の直接計算ではない。
旧コードの可動カット、非対称節点の上界、五群の次元・真接触恒等式は
特定節の既証明を入力とし、本節で改めて証明しない。

## 第9行：共通標点のBRAIDと有限区間の分離

HALL_WINDOW の \(3t\le b\) または \(t^2+(a+3)t\le2(a-7)L\)
を先に適用する。\(b\ge150a,\ b/3<t\le12b/25\) の残りは
BRAID_WINDOW §2 から SIX_GATES §§1–2 の実混合試験へ入る。
その他は同稿 §3 の区間で、\(R(t)\) の単調性と連続する床差から
各所有者の \(M_i,K_i,d_i\) を上下から抑える。刻み分割では
各整数端の後に直ちに次の区間が始まり、失敗した単一点を通さない。
合格した普通・駐車・埋込の条件を BRAID_WINDOW §1 の
実局所行に戻す。パリティ標点を同じ追加枠に置くときは異なるドナー、
駐車で使う通常座標は使用済み座標を差し引いた残余であり、係数核
を縮めた後も該当する中核座標上で単射なので二重勘定がない。
[共通標点の補証](../../PaperProofFromH3-LargeAxis/MiddleAxes/BRAID-COMMON.ja.md)
が受信先ごとの非零条件を一つの生配置に載せ、極限の正規化を戻して
元の接行列の非零小行列式を得る。993,694区間の固定ログは
条件の整数検証であって、個々のテンソル階数ではない。
混合時の SIX_GATES 幾何、CUBEROOT の局所階数、
HALL_WINDOW の先行幾何は引用のまま。

## 第10行：PROJECTIVEの幅出口と接触出口

\(s=\lfloor Q\rfloor,\ Y=E-sL,\ W=s(s-1)\)。
\(t>b\) と \(E>3b\) から
\[
2<3b/L<Q<a/(3+2(a-2)/b)<a/3,\quad 2\le s\le15,\quad 3s+1\le a.
\]
標準非負予算および等号定理を先に適用すると
\(0<Y<L-s(s+1)\)。実際 \(E=sL\) は非負であり、
\(E\ge f(s+1)\), \(f(u)=u(L-u+1)\) なら、
標準添字が \(s+1\) 以上で \(E<(s+1)L\) なので非負。
固定 PROJECTIVE_COVER の各葉を、展開後の連続比率箱で解釈する。
\(1,202=228+92+882\) はそれぞれ空・幅・射影箱の数である。

- 幅葉は \(s\ge8,\ Y^2+2WY\le3LW,\ L\ge5a-2\)。
  この条件で FORTYEIGHT §1 の幅構成だけを、\(M=3\) で使う。
  \(\ a\ge3s+1\ge 2s+3\) は二所有者の商テストに足りる。
  \(a=3s+1\) のとき \(Q>s\) から \(b>2s(a-2)>4W\) なので
  \(Y<W,\ L\le2(W+Y)\) は起こらない。
  [割当](../../PaperProofFromH3-RankContradiction/Width/ALLOCATION.md)
  を入力に [実幅の幾何](../../PaperProofFromH3-RankContradiction/Width/WIDTH_GEOMETRY.md)
  が同じ本物の微分・外部標点で全射を得る。この枝は \(a\ge48\) 全体の定理を
  引用しない。
- 射影葉の三容量比較は、総和 \(E+k\) の均等列サイズの任意一列を
  除いた全出力で PROJECTIVE_RECORD の \((P)\) を保証する。
  [共通射影記録](../../PaperProofFromH3-Projective/Projective/PROJECTIVE-GLUING.ja.md)
  によりその記録は実放射商一つから来る。これはまだ階数結論ではない。
  共通配置での真の接触旗・可動消滅空間の次元評価を適用し、
  \(K=\lceil E/(b-1)\rceil\) として
  \(m+j\le b-k,\ m\le b-K+1\) を同時に満たす枝とその否定の枝を分ける。
  前者の必要条件 \(k<Q+1+\max(U,1/(Q-1))\), \(U=L/t\) は
  整数容量下限に矛盾し、後者は
  \(w\le a+\max(k,K-1)-3\) のもと平方根を下丸めした
  罰則上界で矛盾する。これらは \(w,g\) を抽象一般位置にする
  推論ではなく、両支持階数を含む同じ実旗の必要条件である。
  [第10行の結論](../../PaperProofFromH3-RankContradiction/ContactFlag/PROJECTIVE-CONCLUSION.ja.md)
  によって全射な実接行列を得る。

いずれも幅・射影葉の判定は算術であり、接空間の全階数は後段の幾何で
導く。すでに除いた \(b\ge400a\) と \(E\le3b\) の入れ子の出口は再適用しない。

## 第11行：狭幅の下側

\(G=t^2+(a+3)t-2(a-7)L\) の符号で分ける。\(G\le0\) では
NARROW_WINDOW の標準非負枝または HALL_WINDOW §1 の**局所** Hall
判定を用いる。幅 \(b\ge4a\) の一様定理を \(b<4a\) に延長しない。
\(G>0\) では CENTERED §2 の標準非負または二方向の一ドナー一パケットを使う。
この行の全292,560形式のうち
標準非負259,730、Hall 4,495、二方向28,335。
[実配置の同時階数補証](../../PaperProofFromH3-RankContradiction/Centered/PROOF.md)
は、差分と補償を実接ベクトルから作り、ラベルに個別に割り当てた
列の非零条件を共通パラメータ上で同時に成立させる。
Hallの容量、任意余白、二方向マスクの厳密整数判定を入力とする。
二方向の上側で tighter slot が出る形式も28,335の内数で別加算しない。

## 第12行：狭幅の上側

\(R=ab-E\) を固定した第三軸区間は、厳密なH3領域で
\[
\max(2L-5,\lfloor (R-1)L/(E+1)\rfloor+1)\le c\le
\min((a-1)(b-1)-1,\lfloor RL/E\rfloor).
\]
これは \(R-1<abc/(L+c)\le R\) の分母を払ったものである。
固定区間で標準非負、分割可能、既証明の縮約分母 \(\le4\) を処理し、
縮約で削るのは**連続末尾だけ**。残余最大 \(x\) に対する同型次元の
証人があれば、同じ \(R\) の小さい第三軸へ射影する。

残余に UPPER47 §2 の CONCENTRATION、HIGHER、INTEGER_CONTACT、
最後に MARKED_FAN §1 と CROSS_COST/CROSS_LIFTS の付いた marked 試験を
順に使う。HIGHER の core 条件は \(3\le k<a,\ b>2k-2\)、
\(T=\lfloor(b-k)/d\rfloor\ge k,\ d=\lceil(E-t')/(b-k)\rceil\ge2\)、
\(0\le t'\le a+k-2,\ p\ge\max(k,d+(d-1)(k-d)_+,t'-k+1)\)、
\(p<a,\ k(p-1)\ge t',\ (a-p)T\ge(a-1)k-t'\)。
ここで \(t'\) は予備商寸法で第三ギャップ \(t\) ではない。
下端の HIGHER のスカラー条件は \(c\) とともに保存される。
対照的に CONCENTRATION/INTEGER_CONTACT/marked の判定を
勝手に単調とせず、上端 \(x\) での全射から射影する。

最後の枝では同一群・異なる同型群・異型群を区別した117順序系の
有限体の非零小行列式だけが補助証明書となる。整数幾何の
射影と群の全標識微分を組み合わせる
[共通記録補証](../../PaperProofFromH3-LargeAxis/MiddleAxes/UPPER47-COMMON.ja.md)
により、和商の支配性を実放射リストに運び、共有セル損失を明示した
真の欠損排除を同じ記録上で適用する。117個はテンソルの
全階数試験数ではない。旧ゲートの ARM/F1 は未使用。
固定ログの1,699,694区間、3,108,036形式には全部分が含まれ、
47 marked 区間の出力だけが上記補助証明書を使う。

## 文字通りの公式 H3 への最後の矢印

いずれの枝も、\(\Phi=\sum_{i=1}^R x_i\otimes y_i\otimes z_i\) の
実際の微分行列で非零の \(abc\) 次小行列を供給する。もし大きい
第三軸の証人を使った場合は、射影後に小さい次元で改めて非零小行列を
選ぶ。各成分は標点座標の整数係数二次式であるため、行列式は
整数係数かつ全次数高々 \(2abc\)。各座標を順に補間し、
\(\{0,\ldots,2abc\}\) 上で非零になる標点組を先に選ぶ。
その**同一の組**で微分が任意の複素目標テンソルへ全射。
汎用ランクの下界、既証明の上端等号、約めた診断行列の階数は
ここで必要ではない。

**証拠の区別：** 本節で確認したのは、固定証明と修正補証の
仮定・端点・到達先の整合、第一静止容量の該当帯での独立証明、
および LINEAR_MIXED 比較の再現である。第9–12行の従来の
再現ログは別ファイルの固定入力。既存の局所幾何をすべて独立に
再証明したわけではないが、この帯で新たな未引用の分岐や
同じ壊れた容量式への依存は残さない。Lean、公式提出、全H3の
他の第一軸の確認を意味しない。
```

### paper/original/seven-eight-closure/LINEAR_NEAR.md

```markdown
# First third of the long-axis gap at linear width

**M.** In strict H3 write $L=a+b-2,\ t=c-L,\ R=\lceil abc/(L+c)\rceil,\ E=ab-R$. Then the actual tangent sum spans dimension $abc$ and the official grid witness exists for
$$ 1\le t\le b/3,\qquad
    (a\ge100,\ b\ge100a)\quad\text{or}\quad(25\le a<100,\ b\ge400a). \tag{1} $$
There is no finite rank premise. The new points are a different three-size word, two transportation tests, and controlled collisions at the small end of the linear-width range.

**Inputs.** Under Friedland/Workstreams/RECT-H3/2026-12-16 at 72f08c7bb48c600aeeb26a8b768d110bcc00f6b8 use five-rows-and-third-width/{WIDE,TINY}.md, interior-switches-and-wide-diagonal/CUBEROOT.md, all-large-first-axes/{SECTOR,SECOND_AND_SMALL_GAPS,FIRST_GAP}.md, boundary-repair-and-million-first-axis/PROOF.md §1 (G73), and exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md (four owners). Also use the archived G49B and canonical positive and equality results as in those papers. The estimates below replace the old numerical ranges; they do not apply those conclusions outside their gates.

Use cyclic owners with $R=am+h,\ 0\le h<a,\ D=2m-b$, owner counts $M_i=m+u_i$, $\sum u_i=h$, $K_i=b-M_i,\ s_i=u_i+u_{i+1},\ d_i=D+s_i$. The full receiver of $i$ is $i+1$ and $\ell_g=c-M_g-M_{g-1}$. Let $N_g=R-M_g-M_{g-1}$ and $X_g=K_g\ell_g-N_g+\sigma_g$ with $\sigma_g$ summing to $\sigma=RL-cE$ and within one of its mean. Then $\sum X_g=\sum M_i d_i$ by direct expansion.

## 1. The range $30\le t\le b/3$

Apply the construction in WIDE with its balanced binary word, centered allocation, no-mixed convention, opposite supplements, private-coordinate rank and independent representatives. We verify all margins. Put $r=t/b$. We have $a\ge25,\ b\ge10000,\ m\ge b/2\ge50a$ in this range. Indeed
$$
 bt/(2L+t)-2<D<bt/(2L+t)+2/a,\qquad
 D\ge13,\quad 2D\le t,\quad D/m\le .251 .
$$
Use $30/(2.02+.003)-2>12$, integrality, and $D<b/7+.08$. The range of cyclic partial sums in WIDE is at most $2b+t+6a\le4.787m$. Hence both regular sizes $p$ at every donor satisfy
$$
 |p-m/2|\le 2.645m/D+2,\qquad .295m\le p\le.705m .
$$
Here the centered range costs half its length and the choice of the median value of $s_i$ costs at most $m/4$ in the numerator as in WIDE §1, with at most one unit for centering and the final floor. For $D\ge25$, $p\ge.393m$. Also
$$
 a-4+t/2\le\ell_g\le rm+1.2a+1\le.358m,\quad \ell_g-d_i-1\ge a-7 .
$$
The upper bound follows by substituting the lower estimate for $D$ in $\ell_g-rm=t-(1+r/2)D-rb/2+a-2-s_{g-1}$. If $D<25$ then $t<27(2.02+1/3)<64$, so $\ell_g\le a+64\le p$ as well. Consequently
$$
 \ell_g\le p\le K_g,\quad p-d_i\ge .14m,\quad
 3(D+2)\le m,\quad 2(D+2)\le K_g.
$$
For the supplement use $d_i/m\le.252$ if $D\ge25$ and $d_i\le26$ otherwise. Notice $\ell_g\ge36$ and $\ell_g-d_i-1\ge18$, so CUBEROOT and private pooling apply at the three lengths $\ell_g,\ell_g-1,\ell_g-2$.

The foreground of WIDE §3 fits since the unassigned ordinary count is at least $(a-2)m-2(m+1)$ and $\sigma_g\le(2L+t)/a+1\le.19m$. Its mixed part is at most $.505m$. For any $s\ge1$ background groups the freely projected supplement size is at least $.14ms$ and $.14ms\ell_g-.505m\ge.705ms$. Thus the same product-space rank increment covers the required lesser of remaining codimension and group sizes. This verifies every margin for the actual WIDE proof.

## 2. Integer sizes for $2\le t\le29$

Use the four-owner criterion whenever $R=\lceil a(2b+t)/4\rceil$ (we have $b\ge3t+8$) and G49B when $h=0$. Otherwise put
$$
 y=t-2D,\qquad 0<e=ay-4h=a(2b+t)-4R\le\frac{at(2a-4+t)}{2L+t}.
$$
In particular $t\le4$ is already covered for $25\le a<100,\ b\ge400a$, since the right side is then less than one. In all remaining cases
$$
 y/4-.083<h/a<y/4,\quad 1\le y\le4,\quad -1\le D\le14.
$$
Indeed $t(2a-4+t)/(4(2L+t))\le29(2+25/100)/800<.083$ when $a\ge100$, and the bound for smaller $a$ is even smaller (less than $.028$). We have $m\ge b/2-1/2\ge4999.5$.

Take these cyclic words, using $h$ ones in any binary case:
* $y=1$: isolate ones. Then $D\ge1$ and the two sizes are $D,D+1$.
* $y=2,D\ge1$: use $\lfloor.16a\rfloor$ nonempty runs of ones and equally many nonempty zero runs. This gives sizes $D,D+1,D+2$.
* $y=3$: isolate zeros. Then $D\ge0$ and the sizes are $D+1,D+2$.
* $y=4,D\ge0$: repeat $(0,2,1)$ exactly $\lfloor a/3\rfloor$ times, append ones in the remaining positions, and change exactly $a-h$ of the twos to ones. This gives sizes $D+1,D+2,D+3$.
* For $t=2$ the two further possibilities are $y=2,D=0$ (isolate ones), and $y=4,D=-1$ (isolate zeros). In these cases the positive size is 1 alone. The zero-size donors only supply their full edge and ordinary rows.

For each positive size $d$ its number $n_d$ of donors is at least $.24a$. Indeed isolated ones or zeros in the first and third cases give two frequencies each at least $.334a$. For $y=2,D\ge1$ the counts are $a-h-r_0,2r_0,h-r_0$ with $r_0=\lfloor.16a\rfloor$, giving the asserted lower bound even at $a=25$. For $y=4,D\ge0$, the counts before changing twos are $r_0,a-2r_0,r_0$ for $r_0=\lfloor a/3\rfloor$. Each change raises the first by one, leaves the middle unchanged and decreases the last by one. Now $r_0-(a-h)\ge.24a$, using $.083a$ and $a\ge100$ or $.028a$ and $a\ge25$. The single-positive cases have at least $.834a$ such donors. Let $d_-$ be the least positive size. In the multiple-size cases $D+y-s_{g-1}$ is in the same interval of positive sizes, and in the two single-size cases it is 1 or 2.

We have the exact identity
$$
 X_g=m(D+y-s_{g-1})-(D+u_g)\ell_g-h+s_{g-1}+\sigma_g,\qquad
 \ell_g=D+y+a-2-s_{g-1}\le a+16 .
$$
Since $\sigma_g\le(4m+2a+31)/a+1$, putting $B_g=D+y-s_{g-1}$ gives
$$
 B_g-.024(D+2)-.021\ \le X_g/m\le B_g+.20 .
$$
The left subtraction improves to $.009(D+2)+.006$ for the smaller-axis range using $m\ge200a$; the right side allows $D=-1$ as well. With $T=\sum X_g$ and $N_d$ now denoting the number of labels from donors of size $d$,
$$
 am(D+y/2-.166)\le T\le a(m+2)(D+y/2),\qquad
 n_dm\le N_d\le n_d(m+2)
$$
by summing the sizes.

For the multiple-size cases the ideals $N_dX_g/T$ are between
$$ .452(n_d/a)m\quad\text{and}\quad1.76(n_d/a)m . $$
For example if $y\le2$ the lower ratio before $m/(m+2)$ is at least $(D-.024(D+2)-.021)/(D+1)$ for $D\ge1$; if $y\ge3$ it is at least $(D+1-.024(D+2)-.021)/(D+2)$ for $D\ge0$. The upper ratios before $(m+2)/m$ are at most $2.20/1.334$ for $y=1,3$ and $3.20/1.834$ for $y=2,4$. In the smaller-axis case the lower coefficient improves to $.650$: use the smaller subtraction above and $D\ge2$ for $y\le2$, $D\ge1$ for $y\ge3$ since $t\ge5$.

As in TINY §2 round the largest row if three sizes occur, keeping its sum. On the second smallest use the congruence of each remaining weighted demand modulo $d_-$, rounding down to that congruence class and adding $d_-$ at distinct targets to restore the sum. The shortfall is a multiple of $d_-$ and less than $ad_-$, by the total identity. Division gives the smallest row. The largest possible entry error is bounded by $d_-+1+(d_-+2)/d_-\le20$. For a single positive size take $X_g$ itself. The resulting integer target counts $q_{dg}$ per size have exact margins and satisfy
$$
  .104m\le q_{dg}\le2.21m .
$$
For the lower bound in the rounded case use $.452\cdot.24-20/4999.5>.104$. For the single-size cases $X_g/m\ge1-.024(D+2)-.021$. In the smaller-axis regime we retain the sharper bounds
$$
 .650(n_d/a)m-20\le q_{dg}\le1.78(n_d/a)m
$$
since $20\le.02(n_d/a)m$.

## 3. Two transports for $2\le t\le29$

In each size class set $n=n_d,\ p=a+17$. Edges from owner $i$ to $i,i+1$ are forbidden. We need every positive group size at least $p$.

For $a\ge100$ use the consecutive target intervals in the original cyclic order, lengths $q_{dg}$ on the circle of length $N_d$. At the $n$ provisional starts of spacing $N_d/n\in[m,m+2]$ permit donor $i$ at $x$ only if
$$ [x-2a-p,\ x+2a+m+2+p] $$
misses both forbidden target intervals. The arc length is at most $1.13m$ using $m\ge50a-.5$. Each of the two forbidden intervals blocks at most four starts since $1.13+2.21<4$. Each enlarged arc meets at most $1.13/.104+2<13$ consecutive intervals; they exclude at most 13 donors (the run and its immediate predecessor). Since $n\ge24$ and $n-8>13$, Hall holds. Place consecutive donor intervals in matched order. Each start moves by at most $2n\le2a$. Every pair at interval distance at most $p$ is thus permitted. We have $4p\le.104m$, and no pair of intervals sums to the circumference. G73's integer boundary repair gives the stated minimum edge size, with no change of margins or forbidden edges.

For $25\le a<100,\ b\ge400a$ preassign $p$ labels on **all** allowed edges. Each interior row retains at least $m-ap>0$ labels. The residual column counts are positive since
$$ q_{dg}-np\ge(n/a)(.650m-ap)-20>0 $$
by $ap/m\le116/200$. In the residual bipartite transportation problem any three donors see all targets. A set of one or two misses at most two targets, and the residual total in its neighborhood is at least
$$
 n(m-ap)-2\cdot1.78(n/a)m
 \ \ge\ .24m\left(a-\frac{a(a+17)}{200}-3.56\right)>2(m+2),
$$
where the concave quadratic is checked at 25 and 99. Thus the weighted Hall criterion holds (or clone donors and targets by their individual residual counts). Integral allocation follows.

At each positive group with $P\ge p$ labels, $P\ge\ell_g$ and $\ell_g-d_i-1\ge3$ by the preceding ranges. Thus $P-\lceil P(d_i+1)/\ell_g\rceil\ge3$. The SECTOR §3 middle pooling proof applies by CUBEROOT on the actual selected group, as in TINY §3; in particular no $P\ge3\ell_g$ restriction is needed. The isolated groups and Hamilton path in SECTOR §§1–2 realize these tests jointly as nonempty rank opens. Sources with zero residual dimension need only their ordinary and full rows. In the $D=-1$ case only high-to-high edges send derivatives; every active path vertex then has $M_i=m+1\ge K_g$ and all other low owners have only ordinary tests. Apply the disjoint-path argument of SECOND_AND_SMALL_GAPS for this case. Thus no generic quotient surjectivity on a low owner of insufficient dimension is assumed.

## 4. The case $t=1$

Here we use FIRST_GAP's collision construction with improved integer transport. We check the arithmetic including its exceptional branch rather than invoke its large width bound.

As before assume $e>0$, otherwise use NEAR_DIAGONAL. By the canonical positive and equality results we may take $nL<E<f(n+1)$, $f(j)=j(L-j+1)$. Set $x=a-2n$. Then
$$
 xb>n(2a-3),\qquad (x-2)b<(n+1)(a+x-3-n/L),\qquad
 0<e\le a(2a-3)/(2b+2a-3)<x .
$$
These follow immediately from $E=\lfloor abL/(2L+1)\rfloor$ as in FIRST_GAP. In particular $x,e$ have the same parity. The smaller-axis case is already covered by $e<1$, so $a\ge100$. Since $n+1>ab/(2L+1)>.49a$, $x<.04a$ and $n(n+1)<L$ gives $b>.22a^2$. If $x\ge5$ the second inequality would give $b<.18a^2$. Hence $x=e+2$, $e=1$ or $2$, and
$$
 b< (a-e)(a+e-1)/(2e)<a^2/(2e).
$$
In particular $a>200$. The first inequality gives $b>(a-4)(2a-3)/8$, so $m=\lfloor b/2\rfloor\ge.120a^2$ (and this is $\lfloor R/a\rfloor$).

Use the geometry of FIRST_GAP: a four-class has four equal full slopes, costing exactly two full rows at each of its four evaluations. Its three within-class differences at each evaluation give twelve genuine derivatives on the assigned uncovered low target. Ordinary tests there supply the fourth middle member per evaluation. Collided labels are never normalized by the vanishing slope difference; all regular labels use the usual distinct full slopes and final separate clusters. The three rank tests there are: (i) at a sacrificed target, its raw demand plus eight per class from its predecessor must be nonpositive; (ii) at an uncovered target with demand $x_*$, use $q_*=\lceil x_*/12\rceil$ classes with $4q_*\le K_g$; (iii) at matched targets use enough ordinary and regular $d=1$ derivatives, with SECTOR as above. At (i) arbitrary exterior ordinary pairs fill the quotient by the actual remaining pivots. At (ii) independent middle class vectors and four independent third vectors within each class give the literal rectangles and the other ordinary pairs are free. At (iii) retain only regular assigned groups in the kernel specialization; collided labels give just their ordinary rows there. These are separate open tests on the same family, as proved in FIRST_GAP.

For even $b=2m$, $a=4h+e$. Separate the $h$ high owners by at least three lows each. The low-to-low targets have raw demand $m-h$; use $e$ uncovered among the second lows after highs (not the last lows before highs), the other $2h$ matched. The high-to-low and low-to-high targets have demands $1-h,3-a-h$ and are sacrificed. Spread $Q=e\lceil(m-h)/12\rceil$ classes within one over the $h$ low-to-high donors, with the required equal number for each uncovered target. There is no forbidden endpoint. We have $Q\le.0214a^2$ and $h\ge.247a$, so $8\lceil Q/h\rceil<.74a<a+h-3$, and $4q_*<m$. Thus the first two tests fit. Total regular supply minus matched demand is $2h^2+h-4Q>0$.

For odd $b=2m+1$ put $l=(a+e)/4$ lows, separated by at least two highs each. The high-to-high targets have demand $2-h$ and are sacrificed. Choose $e$ uncovered lows; the remaining $l-e$ lows (demand $m+l$) and the $l$ highs following lows (demand $m-h+1$) are matched. Spread $Q=e\lceil(m+l)/12\rceil$ classes within one over the $2l-e$ high-to-high donors. Now $Q\le.0214a^2$ by $em<a^2/4$ and $l\le.253a$, so $8\lceil Q/(2l-e)\rceil<.40a<h-2$ and $4q_*<m+1$. Total regular supply minus matched demand is $2l^2+l-e-4Q>0$.

In both cases let $N\ge.49a$ be the number of regular donors, equal to the number of matched targets. Spread the surplus within one over those targets. Their new counts are in $[m-a,m+3a]$ since each surplus is at most $a^2$. The regular donors' remaining counts lie in $[m-a,m+1]$. Use the circular matching argument of §3 with the matched target intervals in any order, the $N$ equally spaced starts of spacing at least $m-a$, and the enlarged arcs $[x-m-p,x+2m+1+p]$. The drift is bounded by $4Q+N<m$: on any prefix before removing four-classes the counts differ by at most one per donor, and the prefix discrepancy of the removed amount from its prorated share is at most $4Q$. Here $a/m\le1/(.120a)<.042$, so each arc has length less than $3.10m$, individual target lengths are at most $1.126m$, and each donor excludes at most ten starts (five per forbidden interval). Each arc meets at most $3.10/.958+2<6$ target intervals, excluding at most twelve donors. Thus Hall holds since $N\ge.49a>22$. G73 applies with $4p\le m-a$ and yields the matched counts in groups of size at least $p$. As in §3 CUBEROOT and the genuine pooling test suffice on these groups; all incidence and membership statements are exactly those just checked for the three collision tests.

Together §§1–4 cover (1). In every case actual open rank witnesses at each receiver give simultaneous rank; reversing the ordered perturbations yields the true full tangent rank, and interpolation of its nonzero integer minor on the standard grid gives the official witness. No claim for smaller widths is made here.
```

### paper/original/seven-eight-closure/LINEAR_MIXED.md

```markdown
# The outer third-axis region at linear middle width

**M, with exact scalar replay C.** In strict rectangular H3 let $L=a+b-2,\ D=c-L,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ Q=E/L$. The literal tangent space at the critical number of points has full span, and the H3 grid witness exists, whenever
$$
 D\ge b/3,\qquad b\ge b_0(a):=
 \begin{cases}
 1000a&7\le a<25,\\
 400a&25\le a<100,\\
 100a&a\ge100 .
 \end{cases}                                                   \tag{1}
$$
The script checks a finite list of **interval inequalities** for the proof, not ranks on sampled formats. Each interval in the argument below covers the entire indicated half-line of widths. No lower bound on the support rank or assumption on the budget slack is made.

Inputs: MIXED_GROWTH in this package; and in Friedland/Workstreams/RECT-H3 at 770ee67351d44ac9d36489d8f7579c205863e9e1, the 2026-12-16 directories five-rows-and-third-width/{TORUS,TORUS_HIGH}.md, linear-outer-width/LINEAR_OUTER.md §§1–3, fixed-axis-and-finite-exception-reduction/{LINEAR_NODAL,ASYMMETRIC_NODAL,OLD_CODE_GROWTH}.md, exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md §3, half-billion-and-middle-strips/FOLDED_CROSSES.md, and the first-axis, second-width and quadratic-width closures in small-axis-and-width-free-reductions, full-second-width-and-small-axis-closure and five-rows-and-third-width, respectively. We use 2026-12-15/linear-50-and-global-negative-packets/WIDE_FREE.md at its own gate, together with the canonical equality and nonnegative-budget theorems. All conormal and growth tests are in characteristic zero.

## 1. The part that does not require a nodal test

Suppose there is a generic defect. We may assume $a<1000,\ E>2b$ by the cited closures. For $Q\ge60$ the canonical index $s\ge\lfloor Q\rfloor$ satisfies $sL<E<(s+1)(L-s)$ after equality and nonnegative budgets. Hence WIDE_FREE gives
$$
                 L>(s-22)s(s-1)>(Q-23)(Q-2)^2.                  \tag{2}
$$

First let $a\ge40,\ Q\le a/4$. For $40\le a<100$ we already have $b\ge a^2$, so apply FOLDED_CROSSES. For $a\ge100$, $b\ge100a$, we apply the finite criterion in §§2–4 of that paper. Put $Y=E/b,\ h=\lceil Y\rceil,\ U=L/D,\ W_0=a+k-3$ where $k$ will be chosen below. As $L/b\le1.01$,
$$
 1.98<Q,\quad Q\le Y\le1.01Q,\quad
 U=\frac{Y+\theta/b}{a-2Y-2\theta/b}<.512,\qquad c>2.95b,
 \quad E+\theta=\frac{abL}{L+c},\quad0\le\theta<1.
$$
Here $(Y+\theta/b)/a\le.252501$. The required slot count follows if
$$
 (a-k)\left(1-\frac{k(h+1)+h}{b}\right)\ge h(k-1-Y)
$$
and $b\ge k(h+1),\ h+1\le k\le a$. We must also have $b>2k-2,\ c>W_0,\ k>\max(C_s,C_b)$ in their notation.

For $Q\le7$ take $k=9$. We have $h\le8,\ U<.083$, so the slot comparison follows from $91(1-89/10000)>48$. By convexity at $Q=1.98,7$,
$C_0=Q+(1+U)Q/(Q-1)<8.264$; the additional $C_1$ only enters for $2<Q<2+U$, where $C_1<4.4$. Also $W_0\le1.06a$ and
$$
 C_b<1.001\left(8.264+\frac{6(1.06)}{295-1.06}\right)<9 .
$$

For $Q\ge7$ take $k=h+2$, so $h\le.2625a,\ k\le.2825a$. The overhead $(h^2+4h+2)/b$ is less than $.18$: for $Q<60$, use $h\le61,\ h/a\le.2625,\ b\ge100a$; for $Q\ge60$, (2) gives $b>(Q-23)(Q-2)^2-1000>30Q^2$ and $h\le1.01Q+1$. Thus the slots fit since $.82(a-k)>2h>h(k-1-Y)$. We have
$$
 C_s=C_0\le Q+1.764,\qquad W_0\le1.253a,\qquad
 \frac{(Q-1)W_0}{c-W_0}\le .427\,Qa/b .
$$
Indeed $1.512\cdot7/6=1.764$. In $C_b$ the extra cost from the prefactor $(b-k+1)/(b-2k+2)$ is at most $.42\,Qa/b$: use $k-1\le1.01Q+2\le1.296Q\le.324a$, $b-2k+2\ge.9935b$, and $Q+1.764+.427Qa/b\le1.257Q$. Hence $C_b\le Q+1.764+.847Qa/b<h+2$ by $h-Q\ge Q(a-2)/b$. The remaining size tests are immediate. This finishes every such low ratio.

If $a\ge240$ and $Q>a/4$, (2) implies $b>a^2$ by substitution at $a=240$ and monotonicity of $(a/4-23)(a/4-2)^2/a^2$. Invoke TORUS_HIGH. We are left with
$$
 7\le a\le39,\quad Y>2,\qquad\text{or}\qquad
 40\le a\le239,\quad Q>a/4.                                   \tag{3}
$$

## 2. Intervals and the genuine contact bound

Use $Y\in(l,h]$ with successive half-integer endpoints starting at $l=2$ in the first range of (3), and successive integer endpoints starting at $l=\lfloor a/4\rfloor$ in the second. Here $h$ no longer denotes a ceiling. Since $D\ge b/3$, writing $A=1+(a-2)/b_0$, we have
$$
 Y\le\frac{a A}{2 A+1/3}<a/2,
 \qquad \beta_-\le\beta=c/b-1\le\beta_+ ,
$$
$$
 \beta_-=\max(1/3,a/(h+1/b_0)-2),\qquad
 \beta_+=aA/l-2 ,
$$
and in the second range we may replace $\beta_+$ by $\min(\beta_+,2)$ since $Q>a/4$ implies $c<3b-a+2$. The assertions follow from $c/b=(L/b)(a/(Y+\theta/b)-1)$. The replay discards only intervals with impossible lower endpoint or disjoint bounds on $\beta$.

Write $m,H,w$ for the actual contacts of TORUS §1.1; in particular $m>0,\ w\le L$, and $m\le L-z$ for the generic first-mark slice rank $z$. We will prove an integer bound $m\le W$ on each interval. The replay checks $1\le W\le b_0+1-\lceil h b_0/(b_0-1)\rceil$, so $m\le b+1-\lceil E/(b-1)\rceil$ for every $b\ge b_0$. By EXACT_CONTACT_FLAG,
$$
 H\le(Q+L/D)m\le Zm,\qquad Z=h+3A .                            \tag{4}
$$
This uses either type of support, with $c-w>1$. The parameter $Z$ in (4) is a scalar, not an annihilator.

### 2.1. A single asymmetric group, $7\le a\le39$

We apply exactly the finite construction of LINEAR_OUTER §§1–3, not its numerical width assumption. Put
$$
 s=\lfloor r/b\rfloor=a-\lceil h\rceil,\quad t=a-1-s=\lfloor l\rfloor\ge2,
 \quad F=r/b-s,\quad N_1=a+s-1,\quad
 C_0=(a-2)(a-l)+N_1,\quad C=C_0/b_0 .
$$
Thus $1-F=Y-t>l-t$. Let $k$ be the normal polynomial rank and put $\lambda=(b-k)/b,\ K=k/b,\ y=(s-1)\lambda$. For $s+1$ nodes, let $\ell$ be the common product corank divided by $k$, $\tau$ the proportion of left degrees $d_i\ge a-1$, and $d_0$ the mean of $\min(d_i-s,t)$. The finite inequalities including the maximal-minor sample loss in LINEAR_OUTER are
$$
 \ell+\tau\le1,\quad d_0\ge t\tau,\quad d_0\ge1-(1-F)/K,\quad
 k-z\le N_1 k/r,\qquad
 \Psi=y(1-\ell-\tau)+\beta(\ell+d_0-F)+K\ell^2<C_0/b .
$$
An additional codimension cost $P$ contributes $P/(kb)$ to the left side.

If $y\le\beta$, then
$$
 \Psi\ge\lambda\min(s-1-\beta,(s-1)(1-1/t)).
$$
Indeed $\Psi\ge y(1-d_0/t)+\beta(d_0-F)$. For $0\le d_0\le1$ use $d_0-F\ge-\lambda(1-d_0)$ and compare the endpoints; for $d_0\ge1$ use $F\le1$ and $\beta\ge y$. The denominator below is checked positive, giving
$$
 W=a-3+\left\lceil\frac{C_0}{\min(s-1-\beta_+,(s-1)(1-1/t))}\right\rceil
                  +\left\lfloor\frac{N_1}{a-h}\right\rfloor .    \tag{5}
$$

For exclusion of $y>\beta$, use the exact rearrangement
$$
 \Psi=(y-\beta)(1-\ell-\tau)+\beta(1-F+d_0-\tau)+K\ell^2 .
$$
Write $X=C/\beta_-<1/2$. Thus $1-F<X$, excluding this case already if $l-t\ge X$. Further $K<X$: if $d_0\le1$, $1-F+d_0-\tau\ge K(1-d_0)+(1-1/t)d_0$, and if $d_0\ge1$ this expression is at least $1-1/t$. Define
$$
 G=(s-1)(1-X)-\beta_+,\quad
 \delta=C/G+X/(t-1),\quad \chi=1-2(s+1)\delta,\quad f=C/(a-h).
$$
The tests on these remaining intervals are
$$
 G>0,\quad X+a^2/b_0<1/2,\quad 0<\delta<1,\quad \chi>f,\quad
 \lfloor f C_0/(1-\delta)^2\rfloor+1\le s ,
$$
$$
                   (1-(1+f)X)(\chi-f)-f/b_0>C .               \tag{6}
$$
We give the details connecting the tests to LINEAR_OUTER §3. We have $1-\ell<\delta$ by bounding $1-\ell-\tau$ and $\tau$ separately, and $k<C_0/(1-\delta)^2$ by $K\ell^2<C_0/b$. In the saturated factors $M(T)=U(T)V(T)$, the constant row combinations of $V$ killing all nodes have dimension at least $k(1-(s+1)\delta)$. Dividing by the node polynomial gives independent rows in the degree-$(t-1)$ sample interpolation space. Its dimension is $tc-r$ and $(tc-r)/c\le1-F+a^2/b<1/2$, as $r/b+r/c\ge a(b+c)/(L+c)$. The two-point disjoint-image result of ASYMMETRIC_NODAL §3 therefore shows that the combinations evaluated at each fresh parameter modulo the row space of $V$ at each sample have dimension at least $\chi k$.

Now take $q'=\lfloor fk\rfloor+1\le s$ fresh parameters. Failure of minimum rank $q'$ for a nonzero combination of the restricted first-arm matrices at any sample costs at least
$$
 (b-k-q'+1)(\chi k-q'+1)-(q'-1)
 \ \ge\ bk[(1-(1+f)X)(\chi-f)-f/b_0] .
$$
Indeed with $V$ and the value of $U$ at that sample fixed, the degree-$s$ increments of $U$ with rows in the node-killing combination space preserve node products and can vary independently at the $q'$ parameters. A fixed active combination therefore gives the determinantal cost on the indicated restricted row space. The projective combination subtracts at most $q'-1$. As in LINEAR_OUTER §3 this is in the ambient factor chart before sample constraints, preserves the gauge subtraction, and the sample bound still holds. By (6) the loss contradicts $\Psi<C_0/b\le C$. Otherwise the true first-arm equations cost $q'$ per sample by the bilinear incidence of that section, also impossible since $q'r/(kb)>f(a-h)=C$. This proves (5) in all cases.

### 2.2. Five simultaneous groups, $40\le a\le239$

Set
$$
 V=\lfloor\max(a/4,l/A)\rfloor+1,\quad g=V-5,\quad N_1=a+g-1,\quad
 C_0=(a-2)(a-l)+N_1 .
$$
Here $V$ is a number of nodes, $10\le V\le\lfloor r/c\rfloor+1$, since $r/c\ge Q$. Divide them as evenly as possible among five groups, writing $s_i+1$ for the respective sizes, so $s_i\ge1,\ \sum_i s_i=g$. Use the degree-$N_1$ polynomial space with equal values within each group, of dimension $a$. The proof of TORUS_HIGH §1 applies without changing the count: all factor degrees or allowances are at least $\lfloor r/c\rfloor$, so evaluations at these $V$ nodes are independent in the factor space before the sample constraints. For normal rank $k$, $u=b-k$ and mean left degree $\bar d$, (2) there gives
$$
 (g-1)u+\sum_{i=1}^{5}\min(0,\beta b-(s_i-1)u)
                  < C_0+\beta b(r/b-\bar d) .                \tag{7}
$$
Indeed each group contribution is its corank proportion times the quantity in the minimum plus a nonnegative correction. We also have $k-z\le N_1k/r$.

A useful sharpening is $r/b-\bar d\le u/b$. Put $s=\lfloor r/b\rfloor,\ F=r/b-s$. All degrees are at least $s$ and at most $(1-F)b$ columns can have degree $s$ by sample interpolation. Thus $r/b-\bar d\le\min(F,(1-F)u/k)\le u/b$.

The replay checks $g-1>\beta_+$ and
$$
 u_0=\left\lceil C_0/(g-1-\beta_+)\right\rceil\in[1,b_0],
 \qquad (\lceil V/5\rceil-2)u_0\le\beta_- b_0,\quad
 (4-\beta_+)b_0\ge C_0 .
$$
Subtract $\beta u$ from the left of (7). This gives a concave function of $u$ which must be $<C_0$. At $u_0$ every minimum is zero and the value is at least $C_0$. At $u=b$ it is at least $(g-1-\beta-\sum_i(s_i-1))b=(4-\beta)b\ge C_0$. Thus $u<u_0$, so one may take
$$
                   W=a-3+u_0+\lfloor N_1/(a-h)\rfloor .         \tag{8}
$$

## 3. Excluding the remaining contact ranks

Below $\pi_0=1-n(n-1)/(2b_0)$ is a lower bound on the probability of distinct columns by a union bound. Put $q_0=\lfloor l\rfloor,\ H_0=ZW$ with $Z$ as in (4). The column dimensions before moving cuts are between $q_0$ and $\lceil h\rceil$ inclusive. The latter bound, valid even at an integral endpoint $Y=h$, replaces $q+1$ in MIXED_GROWTH (M): only the actual bound $q_j$ on each cut dimension cost was used. Likewise the ordered-pivot variant may use just $q_0$ forms at each position.

For (5) use the long selection of MIXED_GROWTH §4 with
$$
  \rho=\lfloor b_0/2-H_0\rfloor>0,\qquad N_0=(a-h)b_0-b_0/2 .
$$
Then $H+\rho\le\lfloor b/2\rfloor$ and $N=r-H-\rho\ge (a-h)b-b_0/2\ge\max(b,2\rho)$; the last comparison holds at $b_0$ by replay and then by $a-h>1$. With $B$ the ordered-pivot sum at $q_0$, the replay finds $n\in[1,32]$ and $\epsilon\in\{1/5,2/5,1/10\}$ for which, putting $T=\min(B,(1-\epsilon)N_0)$,
$$
 \pi_0>0,\qquad
 d=(\pi_0 T/\rho)^{1/n},\qquad
 d\left(1-\frac{na}{N_0-T}\right)>
                 A(1+H_0/\rho)+H_0/b_0 .                      \tag{9}
$$
This contradicts (A), since for $d'<d$ the strict size condition holds and $N-(d')^n\rho/\pi\ge N_0-T$. Let $d'\uparrow d$.

For (8) choose $\rho=\lceil(a-Z)m\rceil$, so $H+\rho\le am$ by integrality. The replay verifies $Z<a,\ W\le b_0-a$ and
$$
 \rho\le\rho_0=\lceil(a-Z)W\rceil,\qquad
 N=r-a\ge N_0=(a-h)b_0-a\ge2\rho_0 .
$$
Therefore the genuine short selection of TORUS §1.1 applies, with $P_*=(H+\rho)w$ and $P_*/(b\rho)\le Aa/(a-Z)$.

Take **four** product-form blocks, unrelated to the five nodal groups. For $i=0,1,2,3$ set
$$
  t_i=\min(q_0,\lfloor(a+3-i)/4\rfloor),\qquad
  n_i=\lfloor(n+3-i)/4\rfloor .
$$
Their dimensions sum to at most $a$ and their multiplicities sum to $n$. Put
$$
 z_0=1-\frac{H_0}{b_0}\sum_i\frac{n_i}{t_i},\quad
 T=z_0\min\left(\prod_i\binom{t_i+n_i-1}{n_i},N_0\right),\quad
 A_0=n(a+\lceil h\rceil H_0/b_0).
$$
For each interval the replay finds $4\le n\le8$ with
$$
 z_0>0,\qquad
 d=\left(\frac{9\pi_0 T}{10\rho_0}\right)^{1/n},\qquad
 d\left(1-\frac{10 A_0}{T}\right)>\frac{Aa}{a-Z}.              \tag{10}
$$
Here $\gamma\min(B_*,N)-d^n\rho\ge\pi T/10>0$, $A_*\le A_0$ in the notation of MIXED_GROWTH with the actual column upper bound. Thus (10) contradicts (M).

Both comparisons are tested by positive rational powers after rearranging, with no approximate roots. The accompanying replay verifies (5)–(10) and their gates on 537 half-unit and 5,172 unit intervals. All branches of (3) are thereby excluded. This proves (1); a nonzero full minor of the literal tangent map has integer coefficients and degree at most $2abc$, so repeated univariate interpolation supplies the required integer-grid witness on $\{0,\dots,2abc\}$.

**O.** No claim about smaller widths or the strip $0<D<b/3$ follows from this proof alone.
```

### Friedland/Workstreams/RECT-H3/2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md

```markdown
# Four consecutive owners: a uniform near-diagonal long-third theorem

**M.** Let $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$ and $t=c-L\ge1$. Write $R=\lceil abc/(L+c)\rceil$. Then the genuine critical tangent map spans dimension $abc$, and the bounded grid witness follows, whenever
$$ 2b>(at-1)(2a-4+t). $$
More generally, for the proof it is enough that $R=\lceil a(2b+t)/4\rceil$ and $b\ge3t+8$. The latter criterion also applies to many cases outside the first sufficient inequality. There is no parity, fixed-$a$, or fixed-$t$ assumption. In particular all fixed long-axis gaps are covered beyond an explicit width, with all gap and width parities. We are not asserting an unrestricted theorem for growing gaps.

## Inputs and rounding

Use the genuine singleton specialization and determinant-coefficient split of SPLIT_GLOBAL.md in Friedland/Workstreams/RECT-H3/2026-12-16/affine-fiber-and-split-global-ranks at d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69. In that manuscript use $A=a,B=b,C=c$. The local original and augmented single-donor tests are G49A and G51A/D, with G52A at the narrow boundary: they apply for $M>K$ and $M\ge K+d-1$, where $M$ is the sending owner's size, $K$ is the receiving quotient dimension and $d$ is the leftover derivative count. The $M=K,d=1$ square test is not assumed here. Known divisible-$a$ cases may use G49B; the argument below also handles them.

We have
$$ \frac{abc}{L+c}=\frac{a(2b+t)}4-\frac{at(2a-4+t)}{4(2b+2a-4+t)}. $$
The first width inequality makes the final term strictly smaller than $1/4$, so rounding gives the second rank criterion. For $a\ge4,t\ge2$ the inequality also gives $b\ge3t+8$ by substitution ($2b>(4t-1)(4+t)$). For $t=1$ it gives $b\ge8$; the proof below in this case only needs $b\ge8$.

Set
$$ m=\lfloor(2b+t)/4\rfloor,\quad y=2b+t-4m\in\{0,1,2,3\},\quad
h=\lceil ay/4\rceil,\quad D=2m-b=(t-y)/2. $$
Then $R=am+h$, $0\le h<a$. We have $D\ge-1$; equality is precisely $t=1,b$ odd. Throughout, the low and high counts are $m$ and $m+1$, and every quotient has dimension at least three. The stated width bounds imply $D+2\le b-m-2$ when $D\ge0$: equivalently $b\ge3D+8$, which follows from $D\le t/2$ and from $D=0$ if $t=1,b$ even.

## Nonnegative D

Index owners cyclically modulo $a$, with
$$ u_i=\lfloor(i+1)h/a\rfloor-\lfloor ih/a\rfloor,\qquad M_i=m+u_i,\qquad K_i=b-M_i. $$
The sum of the bits on every four consecutive positions is at least $\lfloor4h/a\rfloor\ge y$. Give each source $i$ the single full receiver $i+1$; the leftover derivative dimension is $d_i=D+u_i+u_{i+1}\ge0$. The single partial destination is $g=i+3$, distinct both from the owner and from its full receiver even at $a=4$.

At this target set $u=u_{i+2},v=u_{i+3}$ and $k=b-m=m-D$. The remaining third length is $c-2m-u-v=D+y+a-2-u-v$ and the ordinary exterior-label count is $R-2m-u-v$. Thus the needed derivative count is the positive part of
$$
x=(k-v)(D+y+a-2-u-v)-(R-2m-u-v)
=m(D+y-u-v)-(D+v)(D+y+a-2-u-v)-h+u+v .
$$
If $D\ge1$ the subtracted product is at least $2$, so $x\le m(D+y-u-v)\le m d_i$ by the four-position inequality. For $D=0$, if $v=1$ the product is at least one and $h\ge1$; if $v=0$, $h\ge u$. This gives the same bound. Since $d_i\le K_g-1$, this demand is within the true capacity $M_i d_i$.

Every exterior source has $M\ge K_g$, and
$$ M_i-K_g=D+u_i+v\ge d_i-1. $$
Thus the cited local ranks apply if $M_i>K_g$. When $M_i=K_g$ and $d_i>0$ one must have $D=u_i=v=0$, $u_{i+1}=1$, and $d_i=1$. Here $y-u\le1$ and $x=m(y-u)-h+u$. If $y-u\le0$ no derivative is needed. If $y-u=1$ then $h\ge u+1$ since $a\ge4$, and $x\le m-1$. Route $m-1$ labels to $g$ and one to waste, using the repeated-color split in SPLIT_GLOBAL.md, not any odd square single-donor formula. This proves the nonnegative case with actual rows.

## Negative D: the odd middle axis, first gap

Here $b=2m+1$, $t=1$, $c=2m+a$, $h=\lceil3a/4\rceil$, and $l=a-h=\lfloor a/4\rfloor\ge1$. Order the owners cyclically in $l$ groups
$$ L_i,H_{i,1},H_{i,2},H_{i,3},\ \text{possibly further high owners,} $$
where each $L$ is low and each $H$ high; distribute all leftover highs arbitrarily. Every full edge goes to the next owner. Then $d=1$ on high-to-high edges and zero otherwise. The positive demand at each target is computed exactly as in the previous section:
* at each $L_i$ it is $m+l$;
* at each $H_{i,1}$ it is $\max(0,m-h+1)$;
* at all other highs it is zero, since their raw demand is $2-h\le0$.

Use $H_{i,1}$ to send $m$ labels to $L_{i+1}$ and one to waste. Use $H_{i,2}$ to send $l$ to $L_{i+1}$, $\max(0,m-h+1)$ to $H_{i,1}$ and the rest to waste. This is possible even without $m\ge h-1$, since $l\le m-1$ by $a\le b=2m+1$ and $m\ge4$. In all cases there are at least two waste labels in the second list: either $h-l\ge2$ or $m+1-l\ge2$. Both lists obey the repeated-color rule, and no destination is its own sender or that sender's full receiver. The case $l=1$ simply wraps back to the same group's low owner.

Only one extension of the ordinary-completion rule is required. At a high target every exterior owner has $M\ge K=m$. At a low target $g$ the active partial donors and their full receivers are all high, hence have $M=m+1=K_g$. Other low owners have $M=m<K_g$. These low owners are **ordinary only**, and their quotient maps are not used by either active donor in the nonzero assigned minor for this target. Therefore leave those other low quotient maps and bases free while testing this target. For fixed surjective $P_g$, any generic list of $m$ projected middle vectors is obtained from $m$ independent vectors of the middle space: lift the list and define the other owner's kernel to be their span, then choose a surjective quotient with this kernel. The third labels also project freely because these owners are not among the removed ones. Thus their ordinary decomposable rows impose one condition each until full rank, by the same irreducibility argument as in §6 of SPLIT_GLOBAL.md. This is an open condition in the original parameters. The finitely many other conditions, including full normalizations and tests at other targets, are met simultaneously by intersecting nonempty opens, not by pretending those low maps stay free after every test is fixed.

Finally the split determinant coefficient and the lifts through the actual two perturbations in SPLIT_GLOBAL.md give the required tangent rank. The genuine full minor has total degree at most $2abc$, so coordinatewise interpolation gives the prescribed integer-grid witness. There is no finite extrapolation or assumption about the rank of an abstract tangent model.
```

## ひな型・到達範囲
```lean
import FourOwnerRounding
import OuterNearReceiverFrame59
import OuterNearReceiverMinor54
#check @RectangularH3.FourOwner.critical_rounding
#check @RectangularH3.PaperOuter44.Receiver.corrected_onto_of_no_relation
```
まず上の定理型の `outer_near5_8_rounding`。各実receiverの X=0 正規化に必要な入力を原四所有者の列から供給できなければ、数値条件だけ合格として保留。外幅全域を主張しない。
## 入力・検証の資料

### EARLY-OUTER/evidence-run/linear_mixed.py

```python
"""Rational verification of uniform ratio intervals (not tensor ranks)."""
from fractions import Fraction as F
from math import ceil, floor, comb, prod
from collections import Counter
assert __debug__

def asymmetric(a,b,l,h,lo,hi):
    # b is always the lower endpoint b0 of a half-line.
    s=a-ceil(h); t=a-1-s; N1=a+s-1
    assert t==floor(l)>=2 and s-1>hi
    C0=(a-2)*(a-l)+N1; C=C0/b
    # Eliminate y > beta.  When 1-F already suffices no rank test is needed.
    X=C/lo
    assert X<F(1,2)
    if l-t<X:
        gap=(s-1)*(1-X)-hi
        assert gap>0 and X+F(a*a,b)<F(1,2)
        delta=C/gap+X/(t-1)
        chi=1-2*(s+1)*delta
        kmax=C0/(1-delta)**2
        f=C/(a-h)
        assert 0<delta<1 and chi>f and floor(f*kmax)+1<=s
        assert (1-(1+f)*X)*(chi-f)-f/b>C
    den=min(s-1-hi,F((s-1)*(t-1),t))
    cap=ceil(C0/den)-1
    return a-2+cap+floor(N1/(a-h))

def grouped(a,b,l,h,lo,hi):
    V=floor(max(F(a,4),l*b/(a+b-2)))+1
    assert V>=10
    g=V-5; N1=a+g-1
    C0=(a-2)*(a-l)+N1
    assert g-1>hi and (4-hi)*b>=C0
    u0=ceil(C0/(g-1-hi))
    assert 1<=u0<=b and (ceil(F(V,5))-2)*u0<=lo*b
    return a-3+u0+floor(N1/(a-h))

def ordered(a,b,q,h,Z,W):
    H=Z*W
    rho=floor(F(b,2)-H)
    N=(a-h)*b-F(b,2)
    assert rho>0 and N>=max(b,2*rho)
    rhs=F(a+b-2,b)*(1+H/rho)+H/b
    co=[1]+[0]*(a-1)
    for n in range(1,33):
        run=0; new=[]
        for j in range(a):
            run+=co[j]-(co[j-q] if j>=q else 0)
            new.append(run)
        co=new; B=sum(co)
        pi=1-F(n*(n-1),2*b)
        assert pi>0
        for eps in (F(1,5),F(2,5),F(1,10)):
            T=min(B,(1-eps)*N)
            bracket=1-F(n*a,N-T)
            if bracket>0 and (rhs/bracket)**n*rho<pi*T:
                return n
    raise AssertionError((a,b,q,h,H,rho,N))

def moving(a,b,q,h,Z,W):
    H=Z*W
    rho=ceil((a-Z)*W)
    N=(a-h)*b-a
    assert 0<Z<a and N>=2*rho and W<=b-a
    rhs=F(a+b-2,b)*a/(a-Z)
    ts=[min(q,(a+3-i)//4) for i in range(4)]
    assert min(ts)>=1 and sum(ts)<=a
    for n in range(4,9):
        ns=[(n+3-i)//4 for i in range(4)]
        assert min(ns)>=1 and sum(ns)==n
        B=prod(comb(t+u-1,u) for t,u in zip(ts,ns))
        pi=1-F(n*(n-1),2*b)
        zeta=1-H/b*sum(F(u,t) for t,u in zip(ts,ns))
        if zeta<=0: continue
        T=zeta*min(B,N)
        A=n*(a+ceil(h)*H/b)
        bracket=1-10*A/T
        if bracket>0 and (rhs/bracket)**n*rho<pi*T*F(9,10):
            return n
    raise AssertionError((a,b,q,h,H,rho,N))

def replay():
    totals=Counter()
    for a in range(7,240):
        b=(1000 if a<25 else 400 if a<100 else 100)*a
        ratio=F(a+b-2,b)
        low=a<40
        t=2 if low else 1
        for i in range(4 if low else a//4,ceil(F(t*a,2))):
            l=F(i,t); h=F(i+1,t)
            if l>=a*ratio/(2*ratio+F(1,3)): continue
            lo=max(F(1,3),a/(h+F(1,b))-2)
            hi=a*ratio/l-2
            if not low: hi=min(F(2),hi)
            if lo>hi: continue
            W=(asymmetric if low else grouped)(a,b,l,h,lo,hi)
            assert 1<=W<=b+1-ceil(h*b/(b-1))
            Z=h+3*ratio
            n=(ordered if low else moving)(a,b,floor(l),h,Z,W)
            totals[('A' if low else 'M',n)]+=1
    for key,v in sorted(totals.items()):print(*key,v)
    print('PASS',sum(totals.values()),'ratio intervals; all widths above the indicated bounds')
if __name__=='__main__': replay()
```

## 検証と提出範囲
既存の研究用定義は変更しない。新規証明に sorry/admit/axiom/native_decide を使わず、独立チェックで許す公理は propext / Classical.choice / Quot.sound のみ。証明書生成や診断用外部計算は可だが、Lean の入力や当該計算結果を仮定にしない。既合格の依存を再実装しない。対象定理に `#print axioms` を付ける。第4版、担当と容量ゲート、公開研究ブランチの方針は維持。公式提出はしない。

復元する場合、同梱の manifest、toolchain とLake設定を配置してから以下を実行。下の順序一覧を BUILD-ORDER.txt とする。自分の新規ファイルは VendorUnit.lean として入力し、必要に応じてモジュール名を合わせる。Gemini がコード案を出すだけならコードブロックを読み、外部リポジトリを開く必要はない。

```bash
lake exe cache get
bash replay-capsule.sh BUILD-ORDER.txt VendorUnit
```

### lean-toolchain

```text
leanprover/lean4:v4.33.1
```

### lakefile.toml

```toml
name = "research_verification"
version = "0.1.0"
defaultTargets = ["ResearchVerification"]

[leanOptions]
autoImplicit = false

[[require]]
name = "formal_conjectures"
git = "https://github.com/google-deepmind/formal-conjectures"
rev = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"

[[lean_lib]]
name = "ResearchVerification"
```

### lake-manifest.json

```json
{
  "version": "1.2.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "url": "https://github.com/google-deepmind/formal-conjectures",
      "type": "git",
      "subDir": null,
      "scope": "",
      "rev": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
      "name": "formal_conjectures",
      "manifestFile": "lake-manifest.json",
      "inputRev": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
      "inherited": false,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/mathlib4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "0df444a360eaa60ab8c11dca51a86af692955474",
      "name": "mathlib",
      "manifestFile": "lake-manifest.json",
      "inputRev": "v4.33.1",
      "inherited": true,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/plausible",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
      "name": "plausible",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/LeanSearchClient",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
      "name": "LeanSearchClient",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/import-graph",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "16f02aa7642864af59f1ff0e384a015994db9118",
      "name": "importGraph",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/ProofWidgets4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
      "name": "proofwidgets",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/aesop",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
      "name": "aesop",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/quote4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "92c15be17b7caf78c2ad767ec40f89052d908d81",
      "name": "Qq",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/batteries",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
      "name": "batteries",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover/lean4-cli",
      "type": "git",
      "subDir": null,
      "scope": "leanprover",
      "rev": "6130a47896ce867c6a4a55373441e59e565bad0f",
      "name": "Cli",
      "manifestFile": "lake-manifest.json",
      "inputRev": "v4.33.0",
      "inherited": true,
      "configFile": "lakefile.toml"
    }
  ],
  "name": "research_verification",
  "lakeDir": ".lake",
  "fixedToolchain": false
}
```

### replay-capsule.sh

```bash
#!/usr/bin/env bash
# Usage: from one capsule directory, after installing the pinned Lean and lake dependencies:
#   bash ../replay-capsule.sh [BUILD-ORDER.txt]
#   bash ../replay-capsule.sh BUILD-ORDER.txt VendorUnit
# Never launch concurrent jobs against the same checkout or proof cache.
set -euo pipefail
order=${1:-BUILD-ORDER.txt}
cap=$(pwd -P)
mkdir -p obj logs
command -v lake >/dev/null
lake env lean --version
lake env bash -c '
  set -euo pipefail
  c=$1; order=$2; shift 2
  export LEAN_PATH="$c/obj:${LEAN_PATH:-}"
  check_module () {
    local m=$1 file="${1//.//}"
    [[ "$m" =~ ^[A-Za-z0-9_.]+$ ]]
    mkdir -p "$(dirname "$c/obj/$file.olean")"
    timeout 180 lean -j1 -M3350 -DwarningAsError=true       -R "$c/src" -o "$c/obj/$file.olean" "$c/src/$file.lean"       >"$c/logs/$m.strict.log" 2>&1 || { cat "$c/logs/$m.strict.log"; return 1; }
    ! grep -Eq "sorryAx|Lean.ofReduceBool" "$c/logs/$m.strict.log"
    timeout 180 leanchecker -v "$m" >"$c/logs/$m.kernel.log" 2>&1 ||
      { cat "$c/logs/$m.kernel.log"; return 1; }
    sha256sum "$c/src/$file.lean" "$c/obj/$file.olean" >"$c/logs/$m.pins"
    printf "strict + kernel: %s\n" "$m"
  }
  while IFS= read -r m; do
    [ -z "$m" ] || check_module "$m"
  done <"$order"
  for m in "$@"; do check_module "$m"; done
' _ "$cap" "$order" "${@:2}"
```


## 復元する既存Leanソース（全文）

非パッケージ依存を下記の順に復元します。Mathlib と依存パッケージは下の固定 Lake 環境を使用。

```text
OuterNearReceiverMinor54
OuterNearReceiverClear56
OuterNearReceiverPivots57
OuterNearReceiverProbe58
OuterNearReceiverFrame59
Coverage
GridBase
Target
Plateau
PlateauEndpoint
FourOwnerRounding
ProjectedLift
ModularLift
ProjectedTangent
SmallModGrid
```

### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave80/OuterNearReceiverMinor54.lean

モジュール: `OuterNearReceiverMinor54`。復元先: `src/OuterNearReceiverMinor54.lean`。SHA-256: `8a88f2724a59fbbf0a8db7f8e141fc5455632f43c7cefd1fb1ae0aa4b33cf3fc`。

```lean
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exact lifting of a common normalized polynomial minor. The caller
supplies actual row operations and the nonzero normalized special minor. -/
namespace RectangularH3.PaperOuter44.Receiver
open Polynomial
open scoped Polynomial BigOperators

theorem lift_normalized_minor {F I : Type} [Field F] [Infinite F]
    [Fintype I] [DecidableEq I]
    (M L N : Matrix I I F[X]) (order : I → ℕ)
    (hrows : L * M = Matrix.of (fun i j => (X : F[X]) ^ order i * N i j))
    (hzero : (N.map (evalRingHom 0)).det ≠ 0) (extra : Finset F) :
    ∃ t : F, t ≠ 0 ∧ t ∉ extra ∧ (M.map (evalRingHom t)).det ≠ 0 := by
  classical
  have hN : N.det ≠ 0 := by
    intro h
    apply hzero
    change ((evalRingHom (0 : F)).mapMatrix N).det = 0
    rw [← (evalRingHom (0 : F)).map_det, h, map_zero]
  have hp : (∏ i, (X : F[X]) ^ order i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ X_ne_zero)
  have hm : M.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hrows
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_mul_column] at h
    exact (mul_ne_zero hp hN) h.symm
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
    (insert 0 (extra ∪ M.det.roots.toFinset))
  refine ⟨t, fun ht0 => ht (Finset.mem_insert.mpr (.inl ht0)),
    fun he => ht (Finset.mem_insert.mpr (.inr (Finset.mem_union.mpr (.inl he)))), ?_⟩
  intro hz
  apply ht
  apply Finset.mem_insert.mpr
  apply Or.inr
  apply Finset.mem_union.mpr
  apply Or.inr
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hm).mpr
  change (evalRingHom t) M.det = 0
  rw [(evalRingHom t).map_det]
  exact hz

#print axioms lift_normalized_minor
end RectangularH3.PaperOuter44.Receiver
```


### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave82/OuterNearReceiverClear56.lean

モジュール: `OuterNearReceiverClear56`。復元先: `src/OuterNearReceiverClear56.lean`。SHA-256: `9263e0da23ffb1988f888676e0ae4d0aa9633a0921a9905c1b4ebcf903d4aed1`。

```lean
import OuterNearReceiverMinor54
import Mathlib.Tactic.Abel

namespace RectangularH3.PaperOuter44.Receiver
open Matrix Polynomial
open scoped Polynomial BigOperators

variable {K O R J : Type} [CommRing K] [Fintype O] [Fintype R]
    [DecidableEq O] [DecidableEq R]

def stack (A : Matrix O J K) (D : Matrix R J K) : Matrix (O ⊕ R) J K :=
  Matrix.of (Sum.elim A D)

def ownerShear (u : Matrix R O K) : Matrix (O ⊕ R) (O ⊕ R) K :=
  Matrix.of fun i j => match i,j with
    | .inl i,.inl j => if j=i then 1 else 0
    | .inr i,.inr j => if j=i then 1 else 0
    | .inr i,.inl j => -u i j
    | .inl _,.inr _ => 0

theorem shear_stack (u : Matrix R O K) (A : Matrix O J K) (D : Matrix R J K) :
    ownerShear u * stack A D = stack A (D-u*A) := by
  classical
  ext i j
  rcases i with i|i
  · simp [Matrix.mul_apply,Fintype.sum_sum_type,ownerShear,stack,ite_mul,Finset.sum_ite_eq']
    rfl
  · simp [Matrix.mul_apply,Fintype.sum_sum_type,ownerShear,stack,ite_mul,Finset.sum_ite_eq',
      sub_eq_add_neg,add_comm]
    rfl

theorem clearOwner_rows_direct (x : K) (u : Matrix R O K)
    (A0 A1 : Matrix O J K) (D : Matrix R J K) :
    ownerShear u * stack (A0+x • A1) (u*A0+x • D) =
      stack (A0+x • A1) (x • (D-u*A1)) := by
  rw [shear_stack, Matrix.mul_add, Matrix.mul_smul, smul_sub]
  congr 1
  abel

theorem lift_cleared_owner_rows {F : Type} [Field F] [Infinite F]
    (u : Matrix R O F[X]) (A0 A1 : Matrix O (O ⊕ R) F[X])
    (D : Matrix R (O ⊕ R) F[X])
    (hzero : ((stack (A0+(X : F[X]) • A1) (D-u*A1)).map (evalRingHom 0)).det ≠ 0)
    (extra : Finset F) :
    ∃ t : F, t≠0 ∧ t∉extra ∧
      ((stack (A0+(X : F[X]) • A1) (u*A0+(X : F[X]) • D)).map (evalRingHom t)).det ≠ 0 := by
  apply lift_normalized_minor
    (stack (A0+(X : F[X]) • A1) (u*A0+(X : F[X]) • D)) (ownerShear u)
    (stack (A0+(X : F[X]) • A1) (D-u*A1)) (Sum.elim (fun _ => 0) (fun _ => 1))
    _ hzero extra
  rw [clearOwner_rows_direct]
  apply Matrix.ext
  intro i j
  cases i <;> simp [stack] <;> rfl

#print axioms lift_cleared_owner_rows
end RectangularH3.PaperOuter44.Receiver
```


### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave83/OuterNearReceiverPivots57.lean

モジュール: `OuterNearReceiverPivots57`。復元先: `src/OuterNearReceiverPivots57.lean`。SHA-256: `b7b334a9f6e0869188d26a58e491f652b7bcc87d736b0b9d212cf064f61113a6`。

```lean
import OuterNearReceiverClear56

namespace RectangularH3.PaperOuter44.Receiver
open Matrix Polynomial
open scoped Polynomial

variable {F O R : Type} [Field F] [Fintype O] [Fintype R]
    [DecidableEq O] [DecidableEq R]

/-- Evaluate the same full square row matrix on owner and quotient
probe columns. No invertibility of the probe matrix is assumed. -/
theorem det_of_owner_quotient_pivots (M T : Matrix (O ⊕ R) (O ⊕ R) F)
    (zero : (M*T).toBlocks₁₂ = 0)
    (owner : (M*T).toBlocks₁₁.det ≠ 0)
    (quotient : (M*T).toBlocks₂₂.det ≠ 0) : M.det ≠ 0 := by
  have eq : M*T = fromBlocks (M*T).toBlocks₁₁ 0
      (M*T).toBlocks₂₁ (M*T).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (M*T)]
    rw [zero]
  intro h
  have hd : (M*T).det = 0 := by rw [Matrix.det_mul,h,zero_mul]
  rw [eq, Matrix.det_fromBlocks_zero₁₂] at hd
  exact mul_ne_zero owner quotient hd

theorem lift_owner_quotient_pivots [Infinite F]
    (u : Matrix R O F[X]) (A0 A1 : Matrix O (O ⊕ R) F[X])
    (D : Matrix R (O ⊕ R) F[X])
    (T : Matrix (O ⊕ R) (O ⊕ R) F)
    (extra : Finset F)
    (h : let B := ((stack (A0+(X : F[X]) • A1) (D-u*A1)).map (evalRingHom 0))*T
         B.toBlocks₁₂=0 ∧ B.toBlocks₁₁.det≠0 ∧ B.toBlocks₂₂.det≠0) :
    ∃ t : F, t≠0 ∧ t∉extra ∧
      ((stack (A0+(X : F[X]) • A1) (u*A0+(X : F[X]) • D)).map (evalRingHom t)).det ≠ 0 := by
  exact lift_cleared_owner_rows u A0 A1 D
    (det_of_owner_quotient_pivots _ T h.1 h.2.1 h.2.2) extra

#print axioms lift_owner_quotient_pivots
end RectangularH3.PaperOuter44.Receiver
```


### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave84/OuterNearReceiverProbe58.lean

モジュール: `OuterNearReceiverProbe58`。復元先: `src/OuterNearReceiverProbe58.lean`。SHA-256: `277e36d53a368b4fb48c36ce37abcc20f500bb38261f9b1de573d81dd14e3b72`。

```lean
import OuterNearReceiverPivots57
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.PaperOuter44.Receiver
open Matrix Module
variable {F O R : Type} [Field F] [Fintype O] [Fintype R]
    [DecidableEq O] [DecidableEq R]

omit [DecidableEq O] [DecidableEq R] in
/-- Restriction to independent actual owner rows is onto. -/
theorem owner_coordinates_onto (A : Matrix O (O ⊕ R) F)
    (ind : LinearIndependent F A.row) : Function.Surjective A.mulVec := by
  change Function.Surjective A.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank, ind.rank_matrix, Module.finrank_pi]

/-- The quotient-row map is evaluated only on probes annihilating the
owner rows. Choose probe columns, not formal replacement rows. -/
theorem actual_pivots (M : Matrix (O ⊕ R) (O ⊕ R) F)
    (ind : LinearIndependent F (M.submatrix Sum.inl id).row)
    (onto : ∀ y : R → F, ∃ x : (O ⊕ R) → F,
      (M.submatrix Sum.inl id).mulVec x = 0 ∧
      (M.submatrix Sum.inr id).mulVec x = y) :
    ∃ T : Matrix (O ⊕ R) (O ⊕ R) F,
      (M*T).toBlocks₁₂=0 ∧ (M*T).toBlocks₁₁=1 ∧ (M*T).toBlocks₂₂=1 := by
  classical
  choose p hp using fun i : O =>
    owner_coordinates_onto (M.submatrix Sum.inl id) ind (Pi.single i (1 : F))
  choose q hq0 hq1 using fun j : R => onto (Pi.single j (1 : F))
  let T : Matrix (O ⊕ R) (O ⊕ R) F :=
    Matrix.of fun k j => Sum.elim (fun i => p i k) (fun i => q i k) j
  refine ⟨T,?_,?_,?_⟩
  · ext i j
    change ((M.submatrix Sum.inl id).mulVec (q j)) i = 0
    exact congrFun (hq0 j) i
  · ext i j
    change ((M.submatrix Sum.inl id).mulVec (p j)) i = (1 : Matrix O O F) i j
    rw [congrFun (hp j) i]
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  · ext i j
    change ((M.submatrix Sum.inr id).mulVec (q j)) i = (1 : Matrix R R F) i j
    rw [congrFun (hq1 j) i]
    by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem det_of_actual_owner_and_quotient (M : Matrix (O ⊕ R) (O ⊕ R) F)
    (ind : LinearIndependent F (M.submatrix Sum.inl id).row)
    (onto : ∀ y : R → F, ∃ x : (O ⊕ R) → F,
      (M.submatrix Sum.inl id).mulVec x = 0 ∧
      (M.submatrix Sum.inr id).mulVec x = y) : M.det ≠ 0 := by
  obtain ⟨T,hz,ho,hq⟩ := actual_pivots M ind onto
  exact det_of_owner_quotient_pivots M T hz (by rw [ho,det_one]; exact one_ne_zero)
    (by rw [hq,det_one]; exact one_ne_zero)

#print axioms det_of_actual_owner_and_quotient
end RectangularH3.PaperOuter44.Receiver
```


### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave85/OuterNearReceiverFrame59.lean

モジュール: `OuterNearReceiverFrame59`。復元先: `src/OuterNearReceiverFrame59.lean`。SHA-256: `2ae023033852b45c16cc68a6978b847791864b83fcb3f42bf1a4d0002fd95a1f`。

```lean
import OuterNearReceiverProbe58

namespace RectangularH3.PaperOuter44.Receiver
open Matrix Module
variable {F O R J K : Type} [Field F]
    [Fintype O] [Fintype R] [Fintype J] [Fintype K]

omit [Fintype O] [Fintype R] in
/-- The columns of P lie in the actual owner annihilator. If they span
it, this tests the entire quotient response, not an artificial enlargement. -/
theorem corrected_onto_iff_on_frame
    (A : Matrix O J F) (B : Matrix R J F) (P : Matrix J K F)
    (hAP : A*P=0) (spanP : ∀ x, A.mulVec x=0 → ∃ v, P.mulVec v=x) :
    (∀ y, ∃ x, A.mulVec x=0 ∧ B.mulVec x=y) ↔
      Function.Surjective (B*P).mulVec := by
  constructor
  · intro h y
    obtain ⟨x,hx,hy⟩ := h y
    obtain ⟨v,hv⟩ := spanP x hx
    refine ⟨v,?_⟩
    rw [← Matrix.mulVec_mulVec,hv,hy]
  · intro h y
    obtain ⟨v,hv⟩ := h y
    refine ⟨P.mulVec v, ?_, ?_⟩
    · rw [Matrix.mulVec_mulVec,hAP,Matrix.zero_mulVec]
    · rw [Matrix.mulVec_mulVec,hv]

/-- Local coefficient kernel test on one shared frame. Surjectivity
does not require its columns to be independent or a square rank test. -/
theorem corrected_onto_of_no_relation
    (A A1 : Matrix O J F) (D : Matrix R J F) (u : Matrix R O F)
    (P : Matrix J K F) (hAP : A*P=0)
    (test : ∀ w : R → F, Matrix.vecMul w ((D-u*A1)*P)=0 → w=0) :
    ∀ y : R → F, ∃ x : J → F,
      A.mulVec x=0 ∧ (D-u*A1).mulVec x=y := by
  let B := (D-u*A1)*P
  have inj : Function.Injective (fun w => Matrix.vecMul w B) := by
    intro a b hab
    change a ᵥ* B = b ᵥ* B at hab
    have hz : Matrix.vecMul (a-b) B=0 := by
      rw [Matrix.sub_vecMul,hab,sub_self]
    exact sub_eq_zero.mp (test (a-b) hz)
  have lin : LinearIndependent F B.row := Matrix.vecMul_injective_iff.mp inj
  have surj : Function.Surjective B.mulVec := by
    change Function.Surjective B.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank,lin.rank_matrix,Module.finrank_pi]
  intro y
  obtain ⟨v,hv⟩ := surj y
  refine ⟨P.mulVec v,?_,?_⟩
  · rw [Matrix.mulVec_mulVec,hAP,Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec]
    exact hv

#print axioms corrected_onto_of_no_relation
end RectangularH3.PaperOuter44.Receiver
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Coverage.lean

モジュール: `Coverage`。復元先: `src/Coverage.lean`。SHA-256: `fd0e2f5c2f8577bdd7264132f9f69882a16fef4372f99a88347c0105890b8679`。

```lean
import Lean

/-!
# Rectangular H3: the exact parameter partition of the manuscript

This module is deliberately independent of Mathlib and tensor algebra.
The deficit is an explicit parameter; the partition holds for every natural deficit.
No geometric statement or certificate is imported as an axiom.
-/
namespace RectangularH3

def L (a b : Nat) : Nat := a + b - 2

def Upper (a b : Nat) : Nat := (a - 1) * (b - 1)

structure Strict (a b c : Nat) : Prop where
  first : 4 ≤ a
  ordered₁ : a ≤ b
  ordered₂ : b < c
  upper : c < Upper a b

structure Inclusive (a b c : Nat) : Prop where
  first : 4 ≤ a
  ordered₁ : a ≤ b
  ordered₂ : b < c
  upper : c ≤ Upper a b

theorem inclusive_cases {a b c : Nat} (h : Inclusive a b c) :
    Strict a b c ∨ c = Upper a b := by
  rcases Nat.lt_or_eq_of_le h.upper with hlt | heq
  · exact Or.inl ⟨h.first, h.ordered₁, h.ordered₂, hlt⟩
  · exact Or.inr heq

/-- Section 4 uses arguments with addition in place of Nat subtraction.
For example, lower means c+6 ≤ 2L and upper means 2L ≤ c+5. -/
inductive Piece (a b c E : Nat) : Prop where
  | firstAxes (ha : a ≤ 12) : Piece a b c E
  | largeFirst (ha : 48 ≤ a) : Piece a b c E
  | smallWide (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : 65 ≤ b) : Piece a b c E
  | early (hc : c ≤ L a b + 4) : Piece a b c E
  | smallDeficit (hE : E ≤ 3 * b) : Piece a b c E
  | smallLower (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : b ≤ 64)
      (hc : L a b + 5 ≤ c) (hc' : c + 6 ≤ 2 * L a b) :
      Piece a b c E
  | smallUpper34 (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : b ≤ 34)
      (hc : 2 * L a b ≤ c + 5) (hE : 3 * b < E) : Piece a b c E
  | smallUpper35 (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : 35 ≤ b) (hb' : b ≤ 64)
      (hc : 2 * L a b ≤ c + 5) (hE : 3 * b < E) : Piece a b c E
  | outer (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 400 * a ≤ b) : Piece a b c E
  | braid (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 4 * a ≤ b) (hb' : b < 400 * a)
      (hc : L a b + 5 ≤ c) (hc' : c ≤ L a b + b) : Piece a b c E
  | projective (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 4 * a ≤ b)
      (hc : L a b + b < c) : Piece a b c E
  | centered (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : b < 4 * a)
      (hc : L a b + 5 ≤ c) (hc' : c + 6 ≤ 2 * L a b) : Piece a b c E
  | upper47 (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : b < 4 * a)
      (hc : 2 * L a b ≤ c + 5) : Piece a b c E

/-- The covering partition has no omitted integer seam. -/
theorem partition (a b c E : Nat) : Piece a b c E := by
  by_cases h₁ : a ≤ 12
  · exact .firstAxes h₁
  by_cases h₂ : 48 ≤ a
  · exact .largeFirst h₂
  by_cases hr : c ≤ L a b + 4
  · exact .early hr
  by_cases he : E ≤ 3 * b
  · exact .smallDeficit he
  have hlate : L a b + 5 ≤ c := by omega
  by_cases hs : a ≤ 24
  · have ha : 13 ≤ a := by omega
    by_cases hw : 65 ≤ b
    · exact .smallWide ha hs hw
    have hb : b ≤ 64 := by omega
    by_cases hlow : c + 6 ≤ 2 * L a b
    · exact .smallLower ha hs hb hlate hlow
    have hup : 2 * L a b ≤ c + 5 := by omega
    by_cases hb34 : b ≤ 34
    · exact .smallUpper34 ha hs hb34 hup (by omega)
    · exact .smallUpper35 ha hs (by omega) hb hup (by omega)
  · have ha : 25 ≤ a := by omega
    have ha' : a ≤ 47 := by omega
    by_cases ho : 400 * a ≤ b
    · exact .outer ha ha' ho
    by_cases hw : 4 * a ≤ b
    · by_cases ht : c ≤ L a b + b
      · exact .braid ha ha' hw (by omega) hlate ht
      · exact .projective ha ha' hw (by omega)
    · by_cases hlow : c + 6 ≤ 2 * L a b
      · exact .centered ha ha' (by omega) hlate hlow
      · exact .upper47 ha ha' (by omega) (by omega)

theorem early_split {l c : Nat} (h : c ≤ l + 4) :
    c < l ∨ c = l ∨ c = l + 1 ∨ c = l + 2 ∨ c = l + 3 ∨ c = l + 4 := by
  omega

#print axioms inclusive_cases
#print axioms partition
#print axioms early_split

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/GridBase.lean

モジュール: `GridBase`。復元先: `src/GridBase.lean`。SHA-256: `86d487adbeac2a0cae1d20580799f2e4d17532cff6d2e92acfa1a1ebc0b46c01`。

```lean
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Reused from the merged upstream reduction R1, blob 34ef7941b6dc9418c877acd25fef135c4b446715.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.lean
Apache-2.0; original contributors retain credit. Only namespace renamed for
standalone research CI; this is not a new mathematical result. -/

namespace ResearchVerification.Friedland.BoundedGrid.Grid

open MvPolynomial

/-- A nonzero polynomial of total degree at most `D` has a nonzero value on
`{0, …, D}` in each coordinate, even if the ambient variable type is infinite. -/
lemma nonvanishing {V : Type*} (P : MvPolynomial V ℂ) (D : ℕ)
    (hP : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ v : V → Fin (D+1), eval (fun i => ((v i).val : ℂ)) P ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨n,f,hf,Q,rfl⟩ := exists_fin_rename P
  apply hP
  suffices hQ : Q=0 by rw [hQ,map_zero]
  let castGrid : Fin (D+1) ↪ ℂ := ⟨fun j => (j.val : ℂ),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S : Finset ℂ := Finset.univ.map castGrid
  apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
  · intro i
    have hq := (degreeOf_le_totalDegree (rename f Q) (f i)).trans hd
    rw [degreeOf_rename_of_injective hf] at hq
    simpa [S] using Nat.lt_succ_of_le hq
  · intro x hx
    have hhit (i : Fin n) : ∃ j : Fin (D+1), castGrid j=x i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hhit
    let v := Function.extend f u (fun _ => (0 : Fin (D+1)))
    have he : (fun i => ((v i).val : ℂ)) ∘ f=x := by
      funext i
      change ((Function.extend f u (fun _ => (0 : Fin (D+1))) (f i)).val : ℂ) = x i
      rw [hf.extend_apply]
      exact hu i
    simpa only [eval_rename,he] using hall v

/-- A degree bound on each entry bounds the determinant through the Leibniz formula. -/
lemma degree_det {I V : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I (MvPolynomial V ℂ))
    (d : ℕ) (hd : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ d*Fintype.card I := by
  classical
  have ci (z : ℤ) : ((z : MvPolynomial V ℂ)).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ) z,totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [ci,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hd (σ i) i)).trans_eq (by simp [Nat.mul_comm])

/-- A surjective specialization of an entrywise quadratic matrix can be chosen with
all parameter coordinates integers between zero and twice the number of rows. -/
lemma quadratic_matrix {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (hm : ∀ i j, (M i j).totalDegree ≤ 2)
    (x₀ : V → ℂ) (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ v : V → Fin (2*Fintype.card I+1),
      Function.Surjective (M.map (eval (fun i => ((v i).val : ℂ)))).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have hs (x : V → ℂ) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁ : eval x₀ L.det=1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det≠0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  have hd : L.det.totalDegree ≤ 2*Fintype.card I := by
    apply degree_det
    intro i j
    change (∑ k, M i k * C (B k j)).totalDegree ≤ 2
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,add_zero] using hm i k)
  obtain ⟨v,hv⟩ := nonvanishing L.det _ hn hd
  refine ⟨v,?_⟩
  let x : V → ℂ := fun i => ((v i).val : ℂ)
  have hdet : (M.map (eval x)*B).det≠0 := hs x ▸ hv
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

end ResearchVerification.Friedland.BoundedGrid.Grid

namespace ResearchVerification.Friedland.BoundedGrid

/-- One complex spanning tangent configuration gives a configuration whose
factor coordinates are integers between zero and twice the tensor dimension. -/
theorem bounded_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1), ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
      ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1), ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) else 0
  have degree (s t : J) : ((MvPolynomial.X s : MvPolynomial J ℂ)*MvPolynomial.X t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hm : ∀ i j, (M i j).totalDegree ≤ 2 := by
    rintro ⟨i,j,k⟩ ⟨t,v|v|v⟩ <;> simp only [M] <;> split <;> first | apply degree | simp
  have action (p q : J → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
      (M.map (MvPolynomial.eval p)).mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, MvPolynomial.eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : J → ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
  obtain ⟨x,y,z,hspan⟩ := h
  have hs : Function.Surjective (M.map (MvPolynomial.eval (pack x y z))).mulVec := by
    intro T
    obtain ⟨u,v,w,hu⟩ := hspan fun i j k => T (i,j,k)
    refine ⟨pack u v w,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (hu i j k).symm
  have hcard : Fintype.card I = a*b*c := by simp [I,Nat.mul_assoc]
  obtain ⟨g₀,hg₀⟩ := Grid.quadratic_matrix M hm (pack x y z) hs
  let g (s : J) : Fin (2*(a*b*c)+1) := Fin.cast (congrArg (fun n => 2*n+1) hcard) (g₀ s)
  have hg : Function.Surjective (M.map (MvPolynomial.eval (fun s => ((g s).val : ℂ)))).mulVec := hg₀
  refine ⟨fun t i => g (t,.inl i), fun t j => g (t,.inr (.inl j)), fun t k => g (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hg (fun s => T s.1 s.2.1 s.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action _ q i j k)

end ResearchVerification.Friedland.BoundedGrid

#print axioms ResearchVerification.Friedland.BoundedGrid.bounded_of_witness
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Target.lean

モジュール: `Target`。復元先: `src/Target.lean`。SHA-256: `82fcfd1e068796a23e5d5f460ecfe04a19a7f36819283bdfc5db641c88d81c4b`。

```lean
import Coverage
import GridBase
import Mathlib.Algebra.Order.Floor.Div

/-!
# Rectangular H3: day-one assembly against the exact bounded-grid target

The inputs below are explicit propositions, not axioms or admitted lemmas.
This file proves that their genuine complex tangent witnesses imply the literal
official grid statement. Formalizing the individual geometric inputs remains
separate. See the manuscript's Proposition 2 and Section 4.
-/

namespace RectangularH3

open scoped Nat BigOperators

def expected (a b c : Nat) : Nat :=
  a * b * c ⌈/⌉ (a + b + c - 2)

def deficit (a b c : Nat) : Nat := a * b - expected a b c

def ComplexSpan (a b c r : Nat) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

def GridSpan (a b c r : Nat) : Prop :=
  let D := 2 * (a * b * c) + 1
  ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The literal official H3 target, not a generic-rank paraphrase. -/
def H3Exact : Prop :=
  ∀ a b c : Nat, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D,
    ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

/-- Reused arbitrary-three-axis grid interpolation; both the bound and
the quantifier order are exactly those of the official target. -/
theorem grid_of_complex {a b c r : Nat} (h : ComplexSpan a b c r) :
    GridSpan a b c r :=
  ResearchVerification.Friedland.BoundedGrid.bounded_of_witness h

theorem exact_iff_grid :
    H3Exact ↔ ∀ a b c : Nat, Strict a b c → GridSpan a b c (expected a b c) := by
  constructor
  · intro h a b c h₀
    exact h a b c h₀.first h₀.ordered₁ h₀.ordered₂ h₀.upper
  · intro h a b c ha hab hbc hc
    exact h a b c ⟨ha, hab, hbc, hc⟩

abbrev SpanAt (a b c : Nat) : Prop := ComplexSpan a b c (expected a b c)

/-- Exactly the sufficient-region statements required by the manuscript's
coverage theorem. This structure has no inhabitant asserted here. -/
structure PaperInputs : Prop where
  firstAxes : ∀ {a b c}, Strict a b c → a ≤ 12 → SpanAt a b c
  largeFirst : ∀ {a b c}, Strict a b c → 48 ≤ a → SpanAt a b c
  smallWide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  early : ∀ {a b c}, Strict a b c → c ≤ L a b + 4 → SpanAt a b c
  smallDeficit : ∀ {a b c}, Strict a b c → deficit a b c ≤ 3 * b → SpanAt a b c
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  outer : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 400 * a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b → b < 400 * a →
    L a b + 5 ≤ c → c ≤ L a b + b → SpanAt a b c
  projective : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b →
    L a b + b < c → SpanAt a b c
  centered : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    2 * L a b ≤ c + 5 → SpanAt a b c

theorem span_of_paper_inputs (p : PaperInputs) {a b c : Nat} (h : Strict a b c) :
    SpanAt a b c := by
  cases partition a b c (deficit a b c) with
  | firstAxes ha => exact p.firstAxes h ha
  | largeFirst ha => exact p.largeFirst h ha
  | smallWide ha ha' hb => exact p.smallWide h ha ha' hb
  | early hc => exact p.early h hc
  | smallDeficit hE => exact p.smallDeficit h hE
  | smallLower ha ha' hb hc hc' => exact p.smallLower h ha ha' hb hc hc'
  | smallUpper34 ha ha' hb hc he => exact p.smallUpper34 h ha ha' hb hc he
  | smallUpper35 ha ha' hb hb' hc he => exact p.smallUpper35 h ha ha' hb hb' hc he
  | outer ha ha' hb => exact p.outer h ha ha' hb
  | braid ha ha' hb hb' hc hc' => exact p.braid h ha ha' hb hb' hc hc'
  | projective ha ha' hb hc => exact p.projective h ha ha' hb hc
  | centered ha ha' hb hc hc' => exact p.centered h ha ha' hb hc hc'
  | upper47 ha ha' hb hc => exact p.upper47 h ha ha' hb hc

theorem official_of_paper_inputs (p : PaperInputs) : H3Exact :=
  exact_iff_grid.mpr (fun _ _ _ h => grid_of_complex (span_of_paper_inputs p h))

#print axioms grid_of_complex
#print axioms exact_iff_grid
#print axioms span_of_paper_inputs
#print axioms official_of_paper_inputs

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Plateau.lean

モジュール: `Plateau`。復元先: `src/Plateau.lean`。SHA-256: `e05e9ca1bd4d780c286a7e61aea5d75765508caab0acc23989efc86c46e84ad6`。

```lean
import Target

/-! Manuscript Lemma 4: the unchanged-rank projection step, and the
ceiling calculation at the inclusive endpoint. The boundary geometry is
not assumed or asserted here. -/

namespace RectangularH3

open scoped Nat BigOperators

theorem ceil_eq_iff {n d r : Nat} (hd : 0 < d) (hr : 0 < r) :
    n ⌈/⌉ d = r ↔ d * (r - 1) < n ∧ n ≤ d * r := by
  constructor
  · intro h
    constructor
    · by_contra! hle
      have : n ⌈/⌉ d ≤ r - 1 := (_root_.ceilDiv_le_iff_le_mul hd).2 hle
      omega
    · exact (_root_.ceilDiv_le_iff_le_mul hd).1 (le_of_eq h)
  · rintro ⟨hlo, hhi⟩
    have hu : n ⌈/⌉ d ≤ r := (_root_.ceilDiv_le_iff_le_mul hd).2 hhi
    by_contra hne
    have hh : n ⌈/⌉ d ≤ r - 1 := by omega
    have : n ≤ d * (r - 1) := (_root_.ceilDiv_le_iff_le_mul hd).1 hh
    omega

/-- Natural-number version of the interval inequalities, with denominators
cleared. In the manuscript E>0 then gives the closed interval by division. -/
theorem critical_plateau {a b c r : Nat} (h₁ : 2 ≤ a + b) (hr : 0 < r)
    (hmax : r ≤ a*b) (hd : 0 < L a b + c) :
    expected a b c = r ↔
      (r-1) * L a b < (a*b-r+1) * c ∧ (a*b-r) * c ≤ r * L a b := by
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hsplit₁ : a*b*c = (r-1)*c+(a*b-r+1)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hsplit₂ : a*b*c = r*c+(a*b-r)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hp₁ : (L a b+c)*(r-1) = (r-1)*L a b+(r-1)*c := by
    rw [Nat.mul_comm (L a b+c), Nat.mul_add]
  have hp₂ : (L a b+c)*r = r*L a b+r*c := by
    rw [Nat.mul_comm (L a b+c), Nat.mul_add]
  unfold expected
  rw [hden, ceil_eq_iff hd hr, hp₁, hp₂]
  constructor
  · rintro ⟨hlo,hhi⟩
    constructor
    · rw [hsplit₁] at hlo
      omega
    · rw [hsplit₂] at hhi
      omega
  · rintro ⟨hlo,hhi⟩
    constructor
    · rw [hsplit₁]
      omega
    · rw [hsplit₂]
      omega

/-- Coordinate projection suffices for the preserved-number-of-labels
argument; a general linear projection is not needed for this interface. -/
theorem span_project_last {a b c c' r : Nat} (hc : c' ≤ c)
    (h : ComplexSpan a b c r) : ComplexSpan a b c' r := by
  classical
  obtain ⟨x,y,z,hspan⟩ := h
  let emb : Fin c' → Fin c := Fin.castLE hc
  refine ⟨x, y, fun t k => z t (emb k), ?_⟩
  intro T
  let extended : Fin a → Fin b → Fin c → ℂ :=
    fun i j k => if hk : k.val < c' then T i j ⟨k.val,hk⟩ else 0
  obtain ⟨u,v,w,hw⟩ := hspan extended
  refine ⟨u,v,fun t k => w t (emb k), ?_⟩
  intro i j k
  simpa [extended,emb,k.isLt] using hw i j (emb k)

theorem grid_on_smaller_critical_plateau {a b c c' : Nat} (hc : c' ≤ c)
    (he : expected a b c' = expected a b c) (h : SpanAt a b c) :
    GridSpan a b c' (expected a b c') := by
  rw [he]
  exact grid_of_complex (span_project_last hc h)

/-- Arithmetic only: at the inclusive boundary the critical number of
labels is c+1. This is independent of the existence of a tangent witness. -/
theorem inclusive_expected {a b c : Nat} (ha : 4 ≤ a) (hb : a ≤ b)
    (hc : c = Upper a b) : expected a b c = c + 1 := by
  have hsplit : a*b = (a-1)*(b-1) + (a-1) + (b-1) + 1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  have hprod : a*b = L a b + c + 1 := by unfold L Upper at *; omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hd : 0 < L a b+c := by unfold L; omega
  have hcd : c ≤ L a b + c := Nat.le_add_left c (L a b)
  have hcpos : 0 < c := by
    rw [hc]
    unfold Upper
    exact Nat.mul_pos (by omega) (by omega)
  have hn : a*b*c = (L a b+c)*c+c := by rw [hprod, Nat.add_mul, Nat.one_mul]
  unfold expected
  rw [hden, ceil_eq_iff hd (by omega), Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, hn]
  constructor
  · omega
  · omega

#print axioms ceil_eq_iff
#print axioms critical_plateau
#print axioms span_project_last
#print axioms grid_on_smaller_critical_plateau
#print axioms inclusive_expected

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave2/PlateauEndpoint.lean

モジュール: `PlateauEndpoint`。復元先: `src/PlateauEndpoint.lean`。SHA-256: `ba8f79fdc5391f6514524da699570812841e28296539cd815449c294028519b5`。

```lean
import Plateau

/-!
# Maximal critical-rank representatives without enumerating third axes

For any strictly admissible point, the formula computes the largest point in
the same rank plateau below a specified cap. Projection of a single witness
there covers the entire interval. No assertion about tangent space is inferred
from arithmetic alone.
-/

namespace RectangularH3
open scoped Nat

def plateauTop (a b r cap : Nat) : Nat :=
  min cap (r * L a b / (a * b - r))

theorem expected_pos_lt_product {a b c : Nat} (h : Strict a b c) :
    0 < expected a b c ∧ expected a b c < a*b := by
  have ha := h.first
  have hab := h.ordered₁
  have hbc := h.ordered₂
  have hc := h.upper
  have hcd : c ≤ a*b-1 := by
    have hm : (a-1)*(b-1) ≤ a*b := Nat.mul_le_mul (by omega) (by omega)
    unfold Upper at hc
    omega
  have hd : a+b+c-2 = L a b + c := by unfold L; omega
  have hden : 0 < L a b + c := by unfold L; omega
  have hL : 1 ≤ L a b := by unfold L; omega
  have hprod : 1 ≤ a*b := Nat.mul_pos (by omega) (by omega)
  have hn : 0 < a*b*c := Nat.mul_pos (by omega) (by omega)
  unfold expected
  rw [hd]
  constructor
  · by_contra! hz
    have := (_root_.ceilDiv_le_iff_le_mul hden).mp hz
    simp only [mul_zero] at this
    omega
  · have hle : a*b*c ≤ (L a b+c)*(a*b-1) := by
      have ht : c ≤ L a b * (a*b-1) :=
        hcd.trans (by simpa using Nat.mul_le_mul_right (a*b-1) hL)
      have hn' : a*b*c = (a*b-1)*c+c := by
        have he : a*b = a*b-1+1 := by omega
        calc
          a*b*c = (a*b-1+1)*c := congrArg (· * c) he
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      rw [hn', Nat.add_mul, Nat.mul_comm c]
      omega
    have := (_root_.ceilDiv_le_iff_le_mul hden).mpr hle
    omega

theorem plateauTop_spec {a b c cap : Nat} (h : Strict a b c) (hcap : c ≤ cap) :
    let r := expected a b c
    let top := plateauTop a b r cap
    c ≤ top ∧ top ≤ cap ∧ expected a b top = r ∧
      ∀ c', c' ≤ cap → expected a b c' = r → c' ≤ top := by
  dsimp only
  let r := expected a b c
  let top := plateauTop a b r cap
  change c ≤ top ∧ top ≤ cap ∧ expected a b top = r ∧ _
  have hr : 0 < r ∧ r < a*b := expected_pos_lt_product h
  have hE : 0 < a*b-r := by omega
  have ha := h.first
  have hab := h.ordered₁
  have h₂ : 2 ≤ a+b := by omega
  have hL : 0 < L a b := by unfold L; omega
  have hden (x : Nat) : 0 < L a b+x := by omega
  obtain ⟨lo,hi⟩ := (critical_plateau h₂ hr.1 hr.2.le (hden c)).mp (rfl : expected a b c = r)
  have hdiv : c ≤ r * L a b / (a*b-r) := by
    exact (Nat.le_div_iff_mul_le hE).2 (by rwa [Nat.mul_comm])
  have hct : c ≤ top := le_min hcap hdiv
  refine ⟨hct, min_le_left .., ?_, ?_⟩
  · apply (critical_plateau h₂ hr.1 hr.2.le (hden top)).2
    constructor
    · exact lo.trans_le (Nat.mul_le_mul_left _ hct)
    · have htop : top ≤ r * L a b / (a*b-r) := min_le_right ..
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hE).1 htop
  · intro c' hc' he
    have hi' := ((critical_plateau h₂ hr.1 hr.2.le (hden c')).1 he).2
    exact le_min hc' ((Nat.le_div_iff_mul_le hE).2 (by rwa [Nat.mul_comm]))

theorem strict_plateauTop_of_cap {a b c cap : Nat} (h : Strict a b c)
    (hcap : c ≤ cap) (hup : cap < Upper a b) :
    Strict a b (plateauTop a b (expected a b c) cap) := by
  obtain ⟨hlo,hhi,_,_⟩ := plateauTop_spec h hcap
  exact ⟨h.first,h.ordered₁,h.ordered₂.trans_le hlo,hhi.trans_lt hup⟩

/-- Compress any bounded third-axis interval to its endpoint at each rank.
This formal connection reduces the number of geometric certificates required;
it does not generate the endpoint witness itself. -/
theorem grid_from_plateauTop {a b c cap : Nat} (h : Strict a b c) (hcap : c ≤ cap)
    (hend : SpanAt a b (plateauTop a b (expected a b c) cap)) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hlo,_,hr,_⟩ := plateauTop_spec h hcap
  exact grid_on_smaller_critical_plateau hlo hr.symm hend

/-- A grid certificate is also a complex witness, with precisely the same
factor arrays. Useful for sharing a certified endpoint across formats. -/
theorem complex_of_grid {a b c r : Nat} (h : GridSpan a b c r) :
    ComplexSpan a b c r := by
  obtain ⟨x,y,z,hw⟩ := h
  exact ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t k => (z t k).val, hw⟩

/-- A sparse atlas lists only nonempty rank-plateau endpoints. Its concrete
certificate proof may use independent modules indexed by rank; there is no
loop descending through the intervening third axes. -/
theorem grid_from_rank_atlas {a b c cap : Nat} (h : Strict a b c)
    (hcap : c ≤ cap) (hup : cap < Upper a b)
    (hatlas : ∀ r, 0 < r → r < a*b →
      let top := plateauTop a b r cap
      Strict a b top → expected a b top = r → GridSpan a b top r) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨hr, hprod⟩ := expected_pos_lt_product h
  obtain ⟨_, _, he, _⟩ := plateauTop_spec h hcap
  have hv := hatlas _ hr hprod (strict_plateauTop_of_cap h hcap hup) he
  apply grid_from_plateauTop h hcap
  unfold SpanAt
  rw [he]
  exact complex_of_grid hv

#print axioms complex_of_grid
#print axioms grid_from_rank_atlas
#print axioms expected_pos_lt_product
#print axioms plateauTop_spec
#print axioms strict_plateauTop_of_cap
#print axioms grid_from_plateauTop
end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave10/Near/FourOwnerRounding.lean

モジュール: `FourOwnerRounding`。復元先: `src/FourOwnerRounding.lean`。SHA-256: `f2fd8f19ef9f84ae1f0c3a15e5e43fc2c874393491974e8ce7f24e328b60fad3`。

```lean
import PlateauEndpoint
namespace RectangularH3.FourOwner
open scoped Nat

theorem one_quarter_rounding {A B D V : ℕ} (hA : 0<A) (hD : 0<D) (hV : V<D)
    (h : A*D=4*B+V) :
    B ⌈/⌉ D = A ⌈/⌉ 4 := by
  let q := A ⌈/⌉ 4
  have hq : 0<q := by
    by_contra! hh
    have he : q=0 := by omega
    have hh' := (ceilDiv_le_iff_le_mul (by decide : 0<4)).1 (show A ⌈/⌉ 4 ≤ q from le_rfl)
    rw [he,Nat.mul_zero] at hh'
    omega
  rcases (ceil_eq_iff (by decide : 0<4) hq).1 (show A ⌈/⌉ 4=q from rfl) with ⟨hlo,hhi⟩
  apply (ceil_eq_iff hD hq).2
  constructor
  · have hh := Nat.mul_le_mul_right D (show 4*(q-1)+1≤A by omega)
    rw [Nat.add_mul,Nat.one_mul,h] at hh
    have hh' : (4*(q-1))*D = 4*(D*(q-1)) := by ring
    rw [hh'] at hh
    omega
  · have hh := Nat.mul_le_mul_right D hhi
    rw [h,show (4*q)*D = 4*(D*q) by ring] at hh
    omega

/-- Uniform exact rounding in the paper's four-owner branch. -/
theorem critical_rounding {a b c t : ℕ} (h : Strict a b c) (ht : c=L a b+t)
    (htp : 0<t) (hw : (a*t-1)*(2*a-4+t)<2*b) :
    expected a b c = (a*(2*b+t)) ⌈/⌉ 4 := by
  have ha := h.first
  have hb := h.ordered₁
  have hL : L a b+2=a+b := by unfold L; omega
  have hD : a+b+c-2=2*b+(2*a-4+t) := by omega
  have hAP : 0<a*t := Nat.mul_pos (by omega) htp
  have hv := Nat.add_lt_add_right hw (2*a-4+t)
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hAP] at hv
  unfold expected
  apply one_quarter_rounding (V:=a*t*(2*a-4+t)) (Nat.mul_pos (by omega) (by omega)) (by omega) (by omega)
  obtain ⟨u,rfl⟩ : ∃ u, a=4+u := ⟨a-4,by omega⟩
  rw [hD]
  have hc' : c=2+u+b+t := by omega
  have hu : 2*(4+u)-4+t=4+2*u+t := by omega
  rw [hc',hu]
  ring

theorem sufficient_width {a b t : ℕ} (ha : 4≤a) (ht : 0<t)
    (hw : (a*t-1)*(2*a-4+t)<2*b) :
    (t=1 ∧ 8≤b) ∨ (2≤t ∧ 3*t+8≤b) := by
  by_cases ht1 : t=1
  · left
    subst t
    have q := (Nat.mul_le_mul (show 3≤a*1-1 by omega)
      (show 5≤2*a-4+1 by omega))
    omega
  · right
    have h2 : 2≤t := by omega
    refine ⟨h2,?_⟩
    have hq := (Nat.mul_le_mul (show 7≤a*t-1 by
      have hh := Nat.mul_le_mul ha h2
      omega) (show 4+t≤2*a-4+t by omega))
    omega

#print axioms one_quarter_rounding
#print axioms critical_rounding
#print axioms sufficient_width
end RectangularH3.FourOwner
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/ProjectedLift.lean

モジュール: `ProjectedLift`。復元先: `src/ProjectedLift.lean`。SHA-256: `91ce7f3e4c5f613867079c21b8635bcbde7098ed2ad13c54e0470c2c8baa0bb5`。

```lean
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Rank via a projection and a kernel block

These are exact linear-map interfaces, with no finite-dimensional or matrix
enumeration assumptions. They let a tangent-rank proof work in a projected
target after accounting for the rows that vanish in that projection.
-/

namespace RectangularH3

section Projected

variable {K M N Q P H : Type*} [Semiring K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup Q] [Module K Q] [AddCommGroup P] [Module K P]
  [AddCommGroup H] [Module K H]

/-- Fill a target by first hitting its projection and then hitting the
remaining vector in the projection kernel. The second lift must produce
actual values of the same map, not independent abstract replacement rows. -/
theorem surjective_of_projected_and_kernel
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q)
    (hp : Function.Surjective (π.comp F))
    (hk : ∀ n ∈ LinearMap.ker π, ∃ m, F m = n) :
    Function.Surjective F := by
  intro n
  obtain ⟨m, hm⟩ := hp (π n)
  change π (F m) = π n at hm
  have hd : n - F m ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, hm, sub_self]
  obtain ⟨u, hu⟩ := hk (n - F m) hd
  exact ⟨u + m, by rw [map_add, hu, sub_add_cancel]⟩

/-- A commuting certificate for the kernel block. The ambient target N
never becomes a computed square matrix. The witness D can be rectangular. -/
theorem surjective_of_projected_lift
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q)
    (e : P →ₗ[K] N) (u : H →ₗ[K] M) (D : H →ₗ[K] P)
    (hp : Function.Surjective (π.comp F))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : F.comp u = e.comp D)
    (hD : Function.Surjective D) :
    Function.Surjective F := by
  refine surjective_of_projected_and_kernel F π hp ?_
  intro n hn
  rw [← he] at hn
  obtain ⟨p, hp⟩ := LinearMap.mem_range.mp hn
  obtain ⟨h, hh⟩ := hD p
  have hcomp := DFunLike.congr_fun hu h
  change F (u h) = e (D h) at hcomp
  exact ⟨u h, by rw [hcomp, hh, hp]⟩

/-- If the projection is onto, the projected and kernel conditions together
are also necessary. -/
theorem surjective_iff_projected_and_kernel
    (F : M →ₗ[K] N) (π : N →ₗ[K] Q) (hπ : Function.Surjective π) :
    Function.Surjective F ↔
      Function.Surjective (π.comp F) ∧
      (∀ n ∈ LinearMap.ker π, ∃ m, F m = n) := by
  constructor
  · intro hF
    exact ⟨hπ.comp hF, fun n _ => hF n⟩
  · rintro ⟨hp, hk⟩
    exact surjective_of_projected_and_kernel F π hp hk

end Projected

section Triangular

variable {K X Y U V : Type*} [Semiring K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Rectangular lower triangular block map. Off-diagonal values are not
needed to certify rank, only to produce preimages. -/
theorem lower_block_surjective (A : X →ₗ[K] U) (B : X →ₗ[K] V) (D : Y →ₗ[K] V)
    (hA : Function.Surjective A) (hD : Function.Surjective D) :
    Function.Surjective (fun x : X × Y => (A x.1, B x.1 + D x.2)) := by
  rintro ⟨u, v⟩
  obtain ⟨x, hx⟩ := hA u
  obtain ⟨y, hy⟩ := hD (v - B x)
  refine ⟨(x,y), Prod.ext hx ?_⟩
  change B x + D y = v
  rw [hy, add_comm, sub_add_cancel]

end Triangular

#print axioms surjective_of_projected_and_kernel
#print axioms surjective_of_projected_lift
#print axioms surjective_iff_projected_and_kernel
#print axioms lower_block_surjective

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/ModularLift.lean

モジュール: `ModularLift`。復元先: `src/ModularLift.lean`。SHA-256: `16c9f93001d3b884e544511e55ff50738ac694aa5e05da43bd7cbeccf0ab1a38`。

```lean
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lift certificates from reduction modulo n to characteristic zero

No map from ZMod n into a characteristic-zero field is assumed.
The proof lifts a modular right inverse entrywise to integers and uses the
fact that a determinant reducing to 1 cannot have been zero. This avoids
choosing or computing a square ambient minor during certificate replay.
-/

namespace RectangularH3

open Matrix

section Base

variable {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  [Field F] [CharZero F]

/-- One nonzero modular determinant suffices for a nonzero characteristic-zero
determinant. There is no primality premise. -/
theorem int_det_nonzero_of_mod {p : ℕ} (A : Matrix I I ℤ)
    (h : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    (A.map (Int.castRingHom F)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h ⊢
  intro hz
  have hcast : ((A.det : ℤ) : F) = (0 : F) := hz
  have hz' : A.det = 0 := Int.cast_eq_zero.mp hcast
  exact h (by rw [hz', map_zero])

/-- Use a modular right inverse for a possibly rectangular integer matrix.
Neither the lifted square product nor its determinant is evaluated. -/
theorem int_matrix_surjective_of_mod_rightInverse {p : ℕ} [Nontrivial (ZMod p)]
    (A : Matrix I J ℤ) (B : Matrix J I (ZMod p))
    (hAB : A.map (Int.castRingHom (ZMod p)) * B = 1) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  let B₀ : Matrix J I ℤ := B.map ZMod.cast
  have hB : B₀.map (Int.castRingHom (ZMod p)) = B := by
    ext j i
    exact ZMod.intCast_zmod_cast (B j i)
  have h₀ : ((A * B₀).map (Int.castRingHom (ZMod p))).det ≠ 0 := by
    rw [Matrix.map_mul, hB, hAB, Matrix.det_one]
    exact one_ne_zero
  have hdet : ((A * B₀).map (Int.castRingHom F)).det ≠ 0 :=
    int_det_nonzero_of_mod _ h₀
  let A' : Matrix I J F := A.map (Int.castRingHom F)
  let B' : Matrix J I F := B₀.map (Int.castRingHom F)
  have hdet' : (A' * B').det ≠ 0 := by
    simpa only [A', B', Matrix.map_mul] using hdet
  have hs : Function.Surjective (A' * B').mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet'))
  intro y
  obtain ⟨u, hu⟩ := hs y
  exact ⟨B'.mulVec u, (Matrix.mulVec_mulVec _ _ _).trans hu⟩

/-- A compact block proof of modular surjectivity can be lifted directly;
there is no need to emit the modular right inverse. -/
theorem int_matrix_surjective_of_mod {p : ℕ} [Nontrivial (ZMod p)]
    (A : Matrix I J ℤ)
    (h : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  exact int_matrix_surjective_of_mod_rightInverse A B hB

/-- Square finite-field kernel certificates imply characteristic-zero
surjectivity. Requires a field structure for the modular matrix. -/
theorem int_square_surjective_of_mod_injective {p : ℕ} [Fact p.Prime]
    (A : Matrix I I ℤ)
    (h : Function.Injective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  have hu : IsUnit (A.map (Int.castRingHom (ZMod p))) :=
    Matrix.mulVec_injective_iff_isUnit.mp h
  have hs : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hu
  exact int_matrix_surjective_of_mod (F := F) A hs

end Base

#print axioms int_det_nonzero_of_mod
#print axioms int_matrix_surjective_of_mod_rightInverse
#print axioms int_matrix_surjective_of_mod
#print axioms int_square_surjective_of_mod_injective

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/ProjectedTangent.lean

モジュール: `ProjectedTangent`。復元先: `src/ProjectedTangent.lean`。SHA-256: `70f36bb079191988b525623567e7957fb9a85395e2a5e5ad06bc842c6072278b`。

```lean
import ProjectedLift
import ModularLift
import Target
import Mathlib.Tactic.Ring

/-!
# Interface to the literal rectangular-H3 tangent matrix

The finite certificate can prove surjectivity of the integral tangent at its
modular coordinates by a projected front + residual test. Lifting to complex
coefficients and then to the bounded integer grid needs no ambient finite
elimination. This module does not discharge any H3 format's certificate.
-/

namespace RectangularH3

open Matrix
open scoped BigOperators

abbrev TensorIndex (a b c : Nat) := Fin a × Fin b × Fin c
abbrev ArmIndex (a b c r : Nat) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

/-- Columns of the literal derivatives with respect to each factor
coordinate. No tensor-product bases need to be expanded by the checker. -/
def tangentMatrix {R : Type*} [Semiring R] {a b c r : Nat}
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R) :
    Matrix (TensorIndex a b c) (ArmIndex a b c r) R :=
  fun (i,j,k) (t,s) =>
    match s with
    | .inl h => if h = i then y t j * z t k else 0
    | .inr (.inl h) => if h = j then x t i * z t k else 0
    | .inr (.inr h) => if h = k then x t i * y t j else 0

theorem tangentMatrix_map {R S : Type*} [Semiring R] [Semiring S] {a b c r : Nat}
    (f : R →+* S)
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R) :
    (tangentMatrix x y z).map f =
      tangentMatrix (fun t i => f (x t i)) (fun t j => f (y t j)) (fun t k => f (z t k)) := by
  ext ⟨i,j,k⟩ ⟨t,s|s|s⟩ <;> simp only [Matrix.map_apply, tangentMatrix] <;>
    split <;> simp

theorem tangentMatrix_action {R : Type*} [CommSemiring R] {a b c r : Nat}
    (x : Fin r → Fin a → R) (y : Fin r → Fin b → R) (z : Fin r → Fin c → R)
    (q : ArmIndex a b c r → R) (i : Fin a) (j : Fin b) (k : Fin c) :
    (tangentMatrix x y z).mulVec q (i,j,k) = ∑ t : Fin r,
      (q (t,.inl i) * (y t j * z t k) + x t i * (q (t,.inr (.inl j)) * z t k) +
        x t i * (y t j * q (t,.inr (.inr k)))) := by
  change (∑ s : ArmIndex a b c r, tangentMatrix x y z (i,j,k) s * q s) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [tangentMatrix, ite_mul, Finset.sum_ite_eq']
  ring

theorem complexSpan_of_tangent_matrix {a b c r : Nat}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    ComplexSpan a b c r := by
  refine ⟨x,y,z,?_⟩
  intro T
  obtain ⟨q,hq⟩ := h (fun (i,j,k) => T i j k)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (tangentMatrix_action x y z q i j k)

theorem complexSpan_of_mod_tangent {a b c r p : Nat} [Nontrivial (ZMod p)]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    ComplexSpan a b c r := by
  let x₀ : Fin r → Fin a → ℤ := fun t i => ZMod.cast (x t i)
  let y₀ : Fin r → Fin b → ℤ := fun t i => ZMod.cast (y t i)
  let z₀ : Fin r → Fin c → ℤ := fun t i => ZMod.cast (z t i)
  have hm : (tangentMatrix x₀ y₀ z₀).map (Int.castRingHom (ZMod p)) =
      tangentMatrix x y z := by
    have hx : (fun t i => Int.castRingHom (ZMod p) (x₀ t i)) = x := by
      funext t i
      exact ZMod.intCast_zmod_cast (x t i)
    have hy : (fun t i => Int.castRingHom (ZMod p) (y₀ t i)) = y := by
      funext t i
      exact ZMod.intCast_zmod_cast (y t i)
    have hz : (fun t i => Int.castRingHom (ZMod p) (z₀ t i)) = z := by
      funext t i
      exact ZMod.intCast_zmod_cast (z t i)
    rw [tangentMatrix_map, hx, hy, hz]
  have hc : Function.Surjective ((tangentMatrix x₀ y₀ z₀).map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod _ (hm ▸ h)
  rw [tangentMatrix_map] at hc
  exact complexSpan_of_tangent_matrix _ _ _ hc

/-- Projected modular certificates feed directly into the existing literal
bounded-grid theorem. Q, P and H are only the certificate spaces. -/
theorem grid_of_mod_projected_tangent {a b c r p : Nat} [Nontrivial (ZMod p)]
    {Q P H : Type*}
    [AddCommGroup Q] [Module (ZMod p) Q] [AddCommGroup P] [Module (ZMod p) P]
    [AddCommGroup H] [Module (ZMod p) H]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (π : (TensorIndex a b c → ZMod p) →ₗ[ZMod p] Q)
    (e : P →ₗ[ZMod p] (TensorIndex a b c → ZMod p))
    (u : H →ₗ[ZMod p] (ArmIndex a b c r → ZMod p)) (D : H →ₗ[ZMod p] P)
    (hp : Function.Surjective (π.comp (tangentMatrix x y z).mulVecLin))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : (tangentMatrix x y z).mulVecLin.comp u = e.comp D)
    (hD : Function.Surjective D) :
    GridSpan a b c r :=
  grid_of_complex (complexSpan_of_mod_tangent x y z
    (surjective_of_projected_lift _ π e u D hp he hu hD))

#print axioms tangentMatrix_map
#print axioms tangentMatrix_action
#print axioms complexSpan_of_tangent_matrix
#print axioms complexSpan_of_mod_tangent
#print axioms grid_of_mod_projected_tangent

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanLowMemory/SmallModGrid.lean

モジュール: `SmallModGrid`。復元先: `src/SmallModGrid.lean`。SHA-256: `e5f362532dbe9f8d22f15bf44bdafbb9c498a5c0695c94f30087ae5ed2b0231b`。

```lean
import ProjectedTangent

/-!
# A small modulus gives a bounded witness directly

When p ≤ 2abc+1, every canonical representative in ZMod p already lies in
the official grid. In this branch, lifting a modular tangent certificate
uses no polynomial interpolation at all.
-/

namespace RectangularH3

theorem grid_of_mod_tangent_of_modulus_le {a b c r p : Nat}
    [NeZero p] [Nontrivial (ZMod p)] (hsize : p ≤ 2 * (a * b * c) + 1)
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (h : Function.Surjective (tangentMatrix x y z).mulVec) :
    GridSpan a b c r := by
  let rep (n : ZMod p) : Fin (2 * (a * b * c) + 1) := ⟨n.val, (ZMod.val_lt n).trans_le hsize⟩
  have hrep (n : ZMod p) : (Int.castRingHom (ZMod p)) ((rep n).val : ℤ) = n := by
    change (((rep n).val : ℤ) : ZMod p) = n
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val n
  let X := fun t i => rep (x t i)
  let Y := fun t j => rep (y t j)
  let Z := fun t k => rep (z t k)
  let A := tangentMatrix
    (fun t i => ((X t i).val : ℤ))
    (fun t j => ((Y t j).val : ℤ))
    (fun t k => ((Z t k).val : ℤ))
  have hm : A.map (Int.castRingHom (ZMod p)) = tangentMatrix x y z := by
    simp only [A, tangentMatrix_map, X, Y, Z, hrep]
  have hc : Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec :=
    int_matrix_surjective_of_mod A (hm ▸ h)
  let pX := fun t i => ((X t i).val : ℂ)
  let pY := fun t j => ((Y t j).val : ℂ)
  let pZ := fun t k => ((Z t k).val : ℂ)
  have hc' : Function.Surjective (tangentMatrix pX pY pZ).mulVec := by
    dsimp only [A] at hc
    rw [tangentMatrix_map] at hc
    simpa only [Int.coe_castRingHom, Int.cast_natCast, pX, pY, pZ] using hc
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨q,hq⟩ := hc' (fun (i,j,k) => T i j k)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
    fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (tangentMatrix_action pX pY pZ q i j k)

theorem grid_of_mod_projected_tangent_of_modulus_le {a b c r p : Nat}
    [NeZero p] [Nontrivial (ZMod p)] (hsize : p ≤ 2 * (a * b * c) + 1)
    {Q P H : Type*}
    [AddCommGroup Q] [Module (ZMod p) Q] [AddCommGroup P] [Module (ZMod p) P]
    [AddCommGroup H] [Module (ZMod p) H]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p) (z : Fin r → Fin c → ZMod p)
    (π : (TensorIndex a b c → ZMod p) →ₗ[ZMod p] Q)
    (e : P →ₗ[ZMod p] (TensorIndex a b c → ZMod p))
    (u : H →ₗ[ZMod p] (ArmIndex a b c r → ZMod p)) (D : H →ₗ[ZMod p] P)
    (hp : Function.Surjective (π.comp (tangentMatrix x y z).mulVecLin))
    (he : LinearMap.range e = LinearMap.ker π)
    (hu : (tangentMatrix x y z).mulVecLin.comp u = e.comp D)
    (hD : Function.Surjective D) :
    GridSpan a b c r :=
  grid_of_mod_tangent_of_modulus_le hsize x y z
    (surjective_of_projected_lift _ π e u D hp he hu hD)

#print axioms grid_of_mod_tangent_of_modulus_le
#print axioms grid_of_mod_projected_tangent_of_modulus_le

end RectangularH3
```
