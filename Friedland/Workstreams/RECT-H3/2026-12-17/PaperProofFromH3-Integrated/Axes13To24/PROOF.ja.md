# 第一軸13〜24：公式H3へ接続する第4〜7行

これは [旧統合稿 §1–2](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md#1-exhaustion-of-the-strict-range) の証明を、公式に必要な入力から読み直した定理単位の接続である。旧統合稿までの固定補題と以前の監査稿を明記して引用し、補題を全部再証明したとはしない。新しい階数サンプル、Lean、提出は用いない。

## 定理（第4〜7行の合成）

整数 \(13\le a\le24\), \(a\le b<c<(a-1)(b-1)\) に対して、
\[
 L=a+b-2,\qquad R=\left\lceil\frac{abc}{L+c}\right\rceil,\qquad E=ab-R.
\]
先行行を除いた \(c\ge L+5,\ E>3b\) を仮定する。下記の固定補題・全件証明書を入力とすると、\(R\) 組の三因子を \(\{0,\ldots,2abc\}\) に先に固定でき、**全ての**複素テンソルに対して、その同一配置における実際の接写像で解が得られる。ここで「実際の接写像」は三種類の変分を元の \(R\) 組の因子に加えた写像であって、定義域の体は \(\mathbb C\) である。

### 1. 境界と臨界階数の固定

\(R=ab-\lfloor abL/(L+c)\rfloor\) より、固定した \((a,b,E)\) に属する全ての厳密許容 \(c\) は
\[
 I_{a,b,E}=\left[
  \max\!\left(b+1,\left\lfloor\frac{(R-1)L}{E+1}\right\rfloor+1\right),
  \min\!\left((a-1)(b-1)-1,\left\lfloor\frac{RL}{E}\right\rfloor\right)
 \right]\cap\mathbb Z.
\]
実際、臨界階数の定義は \((R-1)(L+c)<abc\le R(L+c)\)、すなわち \((E+1)c>(R-1)L\), \(Ec\le RL\) である。分母 \(E\) は正。各行ではこの区間を当該範囲で切る。\(b=64/65\), \(b=34/35\), \(c=2L-6/2L-5\) は整数上の隣接で、欠落がない。

| 主表の行 | 厳密な追加範囲 | 出口 |
|---|---|---|
| 4 | \(b\ge65\) | TWELVE の「12〜24軸・幅65以上の統合部」のうち \(a\ge13\)。 |
| 5 | \(b\le64,\ L+5\le c\le2L-6\) | LOWER の割当と PACKETS31。 |
| 6 | \(b\le34,\ c\ge2L-5\) | LOWER34 と EXCEPTIONAL_COLUMNS。 |
| 7 | \(35\le b\le64,\ c\ge2L-5\) | UPPER35。 |

\(a\le b\) は全行に残る。なお \(L\ge24\) だから第6〜7行の \(c\ge2L-5\) は \(c\ge L+5\) を自動的に含む。\(c\le2L-6\) なら \(E\ge\lfloor ab/3\rfloor\ge4b>3b\)。従って第5行は数え直しても、LOWER の26,430形式を削っていない。[独立整数集計](COVERAGE.log)は第5行26,430、第6行25,726、第7行77,642形式（各26,430、15,783、53,416臨界階数区間）を再現する。これは被覆検査であって階数検査ではない。

### 2. 第4行：広幅統合だけを呼ぶ

\(t=c-L\) とする。[TWELVE 統合の原典](https://github.com/miracleyacchi-lab/open-math-research/blob/1660eff1a996e3ec08a68beabc19a621409667b0/Friedland/Workstreams/RECT-H3/2026-12-16/twelve-sixtyfive-and-seam-atlas/PROOF.md) と [広幅補証](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-SmallActualRecords/Wide/PROOF.md) の呼出しは次の通り。

| 幅 | \(5\le t\le L-6\) | \(t\ge L-5\) |
|---|---|---|
| \(65\le b\le273\) | NEAR12 | MARKED_ATLAS |
| \(274\le b\le599\) | NEAR12 | NARROW_FANS（CORE_FANS の該当データを併用） |
| \(b\ge600\) | \(4t\le3b\) は NINE_TWENTYFOUR、\(4t>3b\) は SEAM_9_24 | CORE_FANS |

NEAR12 の \(12\le a\le24\), \(65\le b\le599\), \(5\le t\le L-6\) にそのまま入る。下側は正予算・可除・四所有者を先に選び、残りに SPLIT_LADDER の実際のパケット差分と、部分受信先をずらした REP の全ピボット補題を用いる。割当と局所階数は原典の固定入力である。幅600以上の下側は二つの解析定理の閾値 \(4t=3b\) で全域を覆い、65〜599の検査を外挿しない。

上側の元の作用域は MARKED_ATLAS が \(65\le b\le273\)、NARROW_FANS が \(274\le b<600\)（いずれも \(12\le a\le24\)）、CORE_FANS が \(b\ge600,\ 9\le a\le24\) で、全て \(c\ge 2L-5\) を要求する。記録の作成では、型 \((n,H)\) の \(k\) 標識群を取り、残幅・残高さを \((b',E')=(b-kn,E-kH)\) と書く。未標識ブロック二型 \((l,r'),(u,v)\) の \(lv-ur'=1\) に対し、個数は \(vb'-uE'\), \(lE'-r'b'\)。固定比較が非負性を与えるため、任意の幅でも実際の整数個のブロックを構成できる。コア扇の隣接有理傾きも同じ行列式1の構成を使う。全変分は元の標点の全空間で許し、試験点のブロック支持に制限しない。自己対は同じ標点群の両腕、異なる同型ブロックは二つの独立な群である。全順序対の非零小行列式条件は一つの原標点族上に引き戻す。

NARROW_FANS で未標識コアから標識記録に戻す場合、最初の \(h\) 個の像がコア商を張る。スカラー核積を移す私有スロットの線形系は \(\lambda F_i+F_{x_0}\) からなり、\(\lambda^{-1}=0\) における正規化極限が全射。有限個の同時開条件から一つの有限 \(\lambda\ne0\) を選ぶ。固定版の \(hT\le B\) により同じ予備行内のスロットを独立に選べ、一般の値を保ったまま元のランク1積へ戻る。これと既存のスカラー予約および記録の正規化を組み合わせて**記録の支配性**を得る。次いで原稿が指定する同じ記録・同じ \(k\) で HIGHER または THIRD の欠損排除を適用する。支配性そのものを全対象テンソルの全射と同一視しない。

ここには \(a=12\) 専用の FOUR_SLOTS、1,110件の末端証明書、SIXTYFIVE のいずれも入らない。他方、NEAR12 の REP 局所階数、600以上の解析不等式、広幅の個別記録証明書と接触旗補題は固定原稿を引用する。

### 3. 第5行：整数の割当から本物の受信先へ

[LOWER](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/LOWER.md) の26,430形式は全て区間内で単一 \(c\) のため、この行では第三軸射影は不要。最初に既存の正予算（\(j=\max\{j:j(L-j+1)\le E\}\), \(E\le jL\)）、可除（\(a\mid R\) または \(a\) 偶数かつ \(a/2\mid R\)）、縮約分母（\(c/\gcd(R,c)\le4\)）を適用し、残る各キーについて decoder が次のどれかを認定する。

| 選択 | 形式数 | 使う含意 |
|---|---:|---|
| canonical / divisible / reduced | 13,169 / 1,192 / 255 | THIRD §1 の固定された十分補題。\(a\mid R\) の場合、\(c>L\) と \(R<ab\) から \(b/2<R/a<b\) で正方な第一・第二軸にも適用可。 |
| centered / split / extra | 9,250 / 146 / 11 | SPLIT_LADDER §§1–4 の実差分、予約枠、逆順の受信先実現。 |
| Hall | 2,376 | HALL_WINDOW §1 の**各 cut の明示検査**。大軸での一律の長さ判定は使わない。 |
| PACKETS31 | 31 | 31の固定キー、普通パケットと有償パケットの同時実現。 |

具体的に \(M_i=\lfloor(i+1)R/a\rfloor-\lfloor iR/a\rfloor\), \(K_i=b-M_i\), \(d_i=M_i-K_{i+1}\), \(e_g=c-M_g-M_{g-1}\), \(N_g=R-M_g-M_{g-1}\), \(X_g=K_ge_g-N_g\) と置く。検査するのは \(M_i,K_i,d_i,e_i>0\), \(\min M_i\ge\max K_i\) と、パケットの実支持・枠・荷重・供給量。任意の受信先 \(g\) では、その \(g\) と前任の第三軸を先に割って \(e_g\) 枠を得る。差分の係数核を保存するため、所有者 \(i\) の中間列は逆の環順で選ぶ。後継 \(i+1\) を既に固定していれば、後継商の値 \(P_{i+1}Y_i\) を固定したファイバー内で受信商の値 \(P_gY_i\) を自由に取れる。理由は \(P_g\) が後継の中間空間上で全射となる非空開条件が、寸法 \(M_{i+1}\ge K_g\) から得られるため。各枠の小行列式はこの同じ自由行列上の非空開条件である。

PACKETS31 のうち7形式では、22個の有償パケットに合計111の余剰方向が要る。それらは普通行の関係を使い、全後継の商をとった実際の係数段階で引き出す。余剰容量の総和だけでは足りず、各所有者の後継に必要な係数列の全射と、純粋積に直した後の枠占有を確認する。[関係行と受信先の補証](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-BackwardLedger/Receivers/PACKET-RECEIVERS.ja.md) により、普通／有償を同じ枠に戻せる。

個別受信先の特殊化を足して結論するのではない。固定の行・列ラベル、固定パケット配置、共通の変形式の上で、各受信先の非零条件を同じ既約な生標点空間に引き戻す。積が非零となる一点で全受信先が同時に張られ、極限を順に戻すと**元の \(R\) 組の**接写像が全射になる。LOWER の全件再現は割当の検査であり、26,430件のテンソル階数実測ではない。詳細な非空性は [Hall補証と各ルートの実現](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-SmallActualRecords/README.md) に固定した。

### 4. 第6・7行：記録の階数と接触排除を別々に使う

先に正予算・可除を選び、縮約分母 \(c/\gcd(R,c)\le4\) が連続する末尾だけを除く。その末尾以外を切り詰めた区間の最後の値を \(x\) とする。固定の選択器に従い、残る各区間に一つの有効な標識数 \(k\) と記録を選ぶ。ここでは \(R>ab/2\ge2L\)（後半は \((a-4)(b-4)\ge8\)）、\(f=E-L>0\)、かつ選択された記録は \(3\le k<a\), \(b>2k-2\) を満たす。

- 第6行の [LOWER34](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/LOWER34.md) では plain・blocks・nested（自己試験の直接版／転置版）と集中列を使う。局所転置 \(p=k\) は外側のベクトル制約が空で、関係基底は恒等、元の全域に対する \(k<a\) の定理を代用しない。EXCEPTIONAL_COLUMNS は通常列を消した後、全例外出力の双対を未知量とする**一つの**未消去連立系で残りを消す。軸交換をした列記録でも余法線比較は元の \((a,b,c)\) で行う。
- 第7行の [UPPER35](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/UPPER35.md) では普通のコアと扇に加え、marked・mixed のブロックを使う。mixed の異種群でも同種群でも、異なる群は二つの標点リスト、自己対は一つを使う。実際に出現しない同型別コピーの試験は不要。

いずれも、有限体 \(\mathbb F_{1009}\) の検査は補助記録**微分**である。固定した元の式に対し、非零ピボットを持つ分母を払った小行列式か、未知量数を変えない未消去系の非零小行列式を持ち上げる。特性零で任意の有限体の核基底がそのまま有効とは仮定しない。各順序対、通常列、例外同時系、中心の単射性は同じ原変数族上の非空開条件として交差するため、実際の一つの同時記録が支配的となる。第6行の3,031系、第7行の1,273系は全件の一致ログがあるが、元のテンソル接行列の階数件数ではない。

**比較は同一の \(k\) と同一の記録に対し行う。** スカラー出口は切り詰めた区間の下端で HIGHER／MARKED_ATLAS の固定比較を通す。たとえば \(D=c-L\) とした強化版は \(f\ge L\), \(E\le(k+1)(b-1)\) のもと
\[
 ((k-1)L-E)D\ge L^2,\quad
 k(b-2k+2)Lf\ge(b-k+1)E^2,\quad
 fDL-L^3\ge(a+k-3)(f^2-L^2).
\]
第一式を通ればその \(D\) の係数は正、第二式は \(c\) と無関係、第三式も増加する。これはこの十分比較の単調性である。

整数出口では上端 \(x\) で、真正な欠損が持つ THIRD §3 (1) と条件付き (2) を満たす \(1\le w<L,1\le g\le f\) を検査する。\(B=L-w\), \(p=w+g\), \(H=E-p\) とし、
\[
 kBg+\max(0,1+Rw-cp)\le pH+\min(\Delta_D,\Delta_P)
\]
も必要。\(s=\min\{s:s(L-s+1)\ge E\}\), \(\ell=\min(k,1+\lfloor w/2\rfloor)\) とすると、採用する上界は
\[
 \Delta_D=k(k-1)\min\{g-\lceil g/(s-1)\rceil,\ (E-2(L-1))_+\},\qquad
 \Delta_P=p\big(k(k-1)-\ell(\ell-1)\big).
\]
\(E>L\) かつ \(E<ab/2\le a(b-1)\) なので \(2\le s\le a\)。前者は同じ双対商の交差、後者は実対の接方向の部分直和から来る二つの別々の上界であり、割引を足さない。CROSS_COST は §1 のみ、CROSS_LIFTS は必要な独立持上げだけ。固定スクリプトはこれらの必要条件を満たす候補を全て含む範囲を走査し、生存候補ゼロなら真正な欠損はない。\(B\le b-k\) の追加改善や \(g\le(s-1)w\) を使わないことは候補を増やすだけ。上端の成功から小さい \(c\) へは**比較の単調性を仮定せず**、同一 \(R\) の第三軸射影で移す。先行小欠損ゲートや別の新しい F1・射影記録を必要としない。

### 5. 全射を公式格子に着地させる

固定した \(R\) 個の対 \((x_i,y_i)\) の放射積が張る空間を \(W\subset A\otimes B\) とする。第三軸の速度から得る像は正確に \(W\otimes C\)。商 \(Q=(A\otimes B)/W\) で \(U_i\) を第一・第二腕の像とすると、余法線ゼロ／受信先完了が必要とする空間は \(\sum_i U_i\otimes z_i=Q\otimes C\)。これは元の接写像の全射と同値である。固定記録で \(\dim Q=E\) を置くときは、既存の標点独立性チャートをそのまま保つ。

\(c\) の大きい側の全射を使った場合は、第三軸の全因子と速度を全射線形射影で移す。元の全射式の全ての項が対応する小さい軸の項になるから、同じ \(R\) で、目的寸法の接写像が全射になる。その後で、その寸法で選んだ実際の \(abc\) 列の小行列式 \(F\) を標点変数の多項式とみなす。各成分が二座標の積（または零）なので、\(F\) は整数係数、各変数の次数は高々 \(2abc\)。多変数の帰納による一変数根数上限から \(\{0,\ldots,2abc\}\) の直積上に \(F\ne0\) の一点がある。その一点を**目標テンソルの前に**選んだ後に速度を解く。これにより [公式H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3) の量化順序と格子制約が保たれる。

### 6. 確認範囲

- **ここで示したこと：** 行の網羅と境界、同じ \(R\) の区間公式、各固定補題の仮定と結論の照合、記録微分と余法線の階数を混同しない受け渡し、同じ \(k\) と上端／下端の使い分け、元の接写像から公式格子までの論理。行間の未被覆は見つからなかった。
- **固定入力のままのこと：** 正予算・可除・縮約、NEAR12/REP の各局所階数、広幅解析と各扇の証明書、接触旗からの必要不等式（HIGHER・THIRD・CROSS_COST §1）、および既存の有限再現。各資料の内部の独立再証明や新しい全面再実行は主張しない。旧稿の全域完証という記述を、それだけで内部の独立監査に数えない。
- **新たな実行：** [独立整数集計](COVERAGE.py) のみ。旧稿と各監査の固定参照は [SOURCES.txt](SOURCES.txt)。この補証は初期行、他の軸、上端の等号、Lean、公式受理を扱わない。
