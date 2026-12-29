Friedland 予想　長方形 H3 の有限 C 箱
2026 年 12 月 29 日　Lean 4.33.1

1　証明した命題

source/Root979.lean の名前空間 RectangularH3.Unified269 を参照。

  fullFC : Box193 (Charge101.unmetBox Unified93.fc)
  afterFC : four951 ↔ three979
  residual979 : residual ↔ three979

fullFC は FC を表す上記の命題そのもの。補題や有限証明書を引数に取らない。
旧 Root269.lean が定める residual は U2、U4、FA、FB、FC の連言だった。
Root951 で既に証明した U4 と今回の FC を使うと、次の 3 項になる。

  RootPortSecond198 (Charge101.unmet Unified93.second)
  Box193 Unified109.finiteA
  Box193 (Charge101.unmetBox Unified93.fb)

exact979 が受け取る previous は H3Exact ↔ residual である。
旧 Unified269.exactRoot の型に一致する。旧 exactRoot の証明本体をこの差分で再検査した
という意味ではない。FC と residual979 は previous に依存しない。
長方形 H3 全体の無条件証明と、上流への提出・採用は今回の結論に含まれない。

2　定義と範囲

L = a+b−2、R = ⌈abc/(L+c)⌉、E = ab−R。GridSpan は整数格子上の R 個の
点の接空間により、任意の複素テンソルをその和で表せるという、既存の命題である。
Box193 は対象の (a,b,R) に対し、literalFiniteWindow0031、Q193 と特定の
既存構成が適用されなかった条件の下で、同じ R の c の上端 smallRankHigh0225
で GridSpan を要求する。正確な引数順序は records/Root979.log にある。

Join965.rootBox では元の仮定から Upper957.Need に必要な条件を取り出す。
既存の否定条件の一部は使わない。25≤a≤47、4a≤b<440 であり、上端、E>3b、
c≥L+28 などを使う。6,808 組は調べた (a,b) の長方形内での個数であり、
FC の仮定をすべて満たす三つ組の個数とは区別する。

3　漏れのない区間検査

a ごとに b=4a から 439 までを連続する窓に分け、合計 973 窓を作った。
各列にしきい値 t を一つ選ぶ。c>t の側では E を変数にし、
E=⌊abL/(c+L)⌋ によって 3b+1 から上を処理する。c≤t の側では
L+28 から c を直接処理する。上側と下側で同じしきい値を使うことも型で確認する。
一つの列について二つの側をつなぐ箇所は Join965.batch、
列の連結は combine、最終範囲を代入するのが AllBands.windows である。

  上側の区間数                      110,147
  下側の区間数                      150,256
  下側の区間に含まれる整数の総数    1,554,688
  個別の DP 証人を使う点               86,260
  それ以外の個別処理                       95

DP は各点についてシフト k と a 個の整数を符号化する。FC953 は各行の条件を検査する。
Details960.dpReject は通過結果を V24Central.DP29.dx38 に戻す。
maskSound はビットが立つ全添字について、検査済みの証人を使えることを証明する。
95 点は 33 点を TwoLite40、47 点を singleBill、14 点を nineReject、残り 1 点を
下記の独立な証明で扱う。Rare962.resolveAll が受け取る最後の仮定は Root979 で解消する。
C++ と Python は証人の探索と配置を行う。Lean 側で全件を decide +kernel により検査し、
探索プログラムの正しさや外部計算の結果を公理にはしない。

4　等号の場合 (27,193,433)

R=3466、L=218、E=1745、RL−cE=3。V24.tex の第7.58〜7.63節、特に式 (48)〜(50)
の拡大した空間 Z を使う。拡大前の次元 p₀≤c を、拡大後の p に使ってはいない。
近い点の結果を R の異なる点に流用することもない。

w<18 は small868 に帰着する。w≥18 で 10 標点に対する既存の二つの評価を使うと、
Cut967.only967 は w=216、p=1727 のみを残す。
z=E−p=18、m=L−w=2、g=p−w=1511、D=1+Rw−cp=866。
従来の評価 D+gm≤wz と D+10mg≤pz はともに等号になる。
式 (48) より、評価形式の張る空間 Φ の次元は pz−D=30220 以下である。

この上界と矛盾する下界を次のように示した。

(1) 各点に付随する Z の部分空間を Cᵢ、物理側の部分空間を Sᵢ とする。
    dim Cᵢ=1511。S の基底 18 本を Sᵢ の和から取り、各基底ベクトルの
    所属先を o(j) とする。基底に使っていない点 a₀ を先頭に選び、
    V₀=Z、V₁=Cₐ₀ とする。順に交わりを取った V₉ は零。
    αⱼ=dim Vⱼ₋₁−dim Vⱼ は非増加であり、α₂ 以下の 8 項の和が 1511 になる。
    実際には α₂≥189 だが、証明では α₂≥100 で足りる。

(2) Wⱼ=V₁+Cₒ₍ⱼ₎ とおくと dim Wⱼ=1511+α₂≥1611 である。
    Cross969.cross969 は、任意の点の集合 J が a₀ を含まず、すべての i∈J で
    W≤V₁+Cᵢ なら dim W+min(216,|J|)≤1727 を与える。
    これは a₀ と J の間の交差セルが与える線形形式が W を消すことと、
    形式の階数を少なくとも min(216,|J|) とする既存補題 grow876 から従う。

(3) 各 Wⱼ について Wⱼ≤V₁+Cᵢ を満たす i≠a₀ は高々 116 個。
    18×116<3465 だから、どの集合にも属さない i を選べる。
    V₁+Cᵢ と Wⱼ の次元は等しいので Cᵢ はどの Wⱼ にも含まれない。
    複素数体は無限体なので、有限個の真部分空間の和集合は Cᵢ を覆わない。
    Avoid971.avoid971 により x∈Cᵢ をすべての Wⱼ の外に選べる。

(4) V₁ と Z の間に U=V₁+ℂx を挿入する。各 j に対し
    U∩Cₒ₍ⱼ₎=V₁∩Cₒ₍ⱼ₎ なので Z から U までの段で従来どおり 18α₂ 次元を得る。
    他方、Sᵢ に非零ベクトルを一つ取って基底を補い直すと、U から V₁ までの段で
    x の方向が少なくとも 1 次元を与える。Strict972.strict972 は二つの段を
    異なる商で数え、重複のない厳密な増加を示す。

(5) 残りの段に従来の評価を適用し、Layer974 と Sum973 で加え合わせる。
    Chain976 により dim Φ≥1511×(18+2)+1=30221。式 (48) の上界と矛盾する。
    用いる階数の一様性、交差セルの評価、V₉=0、各 Sᵢ の次元条件は同じ点で
    成立させている。別の一般点での結論を同時成立とみなす必要はない。

5　照合と再検査

今回の追加分は 198 モジュール。22 本の証明・検査用モジュール、170 本の区間と個別の
証明書、6 本の結合用モジュールからなる。source/ に全ソース、records/ に各回の
成功記録、verification.tsv に SHA-256、経過秒とピークメモリを収録。
空の .log はコンパイル時に出力がなかったファイルを表す。
.lean と .olean の SHA-256 は各 .PASS にも記録している。検証時の設定は
warningAsError=true、debug.skipKernelTC=false、独立検査は leanchecker -v。
Root979 の出力で使われている公理は propext、Classical.choice、Quot.sound のみ。

Audit979.lean は保存済みの旧 Root269.olean の residual の末項を読み、
今回の fullFC の型と構文木で比較する。残項が旧連言の第 1、3、4 項に一致すること、
exact979 の前提が旧 exactRoot の型であることも調べる。
records/audit979.log と records/graph979.check が照合結果である。
過去の証明と依存をすべてソースから再構築したわけではない。旧版の依存を含む
1,992 個のプロジェクト用オブジェクトは SHA-256 固定で読み込む。
旧版での復旧可能なソースと、オブジェクトのみが残る依存の区別は、下記の U4 復旧版の
modules.tsv、README.ja.txt を参照。新規 198 本はすべてソースから検査した。

同じ環境を用意するには、先に H3_U4_Recovery951.zip の README.ja.txt を参照。
E は env65.sh と runtime、math のあるディレクトリ、C は H3_U4_Objects950.tar.zst
の展開先で objects/ を含むディレクトリ、U は H3_U4_Recovery951.zip の展開先で
oldlink/ と old/ のあるディレクトリ。いずれも絶対パスで指定する。
H3_FC_Root979.zip の展開先で次の各コマンドを使える。

    sha256sum -c --quiet SHA256SUMS
    python3 check_records.py
    bash replay.sh "$E" "$C" "$U" root
    bash replay.sh "$E" "$C" "$U" kernel
    JOBS=2 bash replay.sh "$E" "$C" "$U" rebuild

root は同梱の検証済みオブジェクトを読み、最終定理をソースから作り直し、独立検査する。
kernel は追加した全モジュールを leanchecker で再検査する。
rebuild は新規 198 本すべてをソースから作り直して各モジュールを独立検査する。
いずれも check_records.py で各ソースと検証記録の対応を調べ、最後に旧版からの依存関係の
差分も検査する。check_records.py 単体では、保存した記録とソースの整合性を点検できる。
旧5入力の定義を移した段階の再検査には U4 復旧版の verify951.sh が使える。
この配布物は追加分であり、Lean、Mathlib、U4 復旧版の大きな依存本体は含めていない。

証明書の生成過程を点検する場合は Linux 上の g++、Python 3.11 以降、Bash で次を実行。

    bash generator/make_witnesses.sh

一時ディレクトリでの生成物と配布ソースをバイト比較し、さらに個々の行に対する
整数条件を別実装で検査する。結果は generator/rebuild.log と generator/audit.log を参照。
analysis/late は分類途中の 95 件、analysis/after の no は当該探索器が解を見つけなかった
ことを表す。最終結果は source/Rare962.lean、source/Win978.lean、source/Root979.lean
を参照。analysis/Root269.lean と analysis/Root951.lean は旧版との対照用である。

6　主要な根拠

H3_U4_Recovery951.zip の papers/V24.tex 第7.58〜7.63節、特に補題7.22と式 (48)〜(50)。
同じ復旧版の source/Both727.lean、source/Axes726.lean。
同じ復旧版の changes/H3_U4_Root894.zip にある work/Grow876.lean、
work/Many878.lean、work/Two868.lean、work/Paper869.lean。
旧入力の宣言は old/Root269.lean と oldlink/Root951.lean。
今回の修正点は source/Cross969.lean、source/Avoid971.lean、source/Strict972.lean、
source/Sum973.lean、source/Layer974.lean、source/Rank975.lean、source/Chain976.lean、
source/Move977.lean、source/Win978.lean の順で追える。
基準の GitHub ブランチは research/h3-recovery-20261229。
U4 までのコミットは 53544013474de286c762234c5d96ce366da15d5f。
FC の主要補題と最後の個別点は 19f5c0a26cf3d9592273c0ebb3fc195cfee884a6。
区間と DP の証明書 170 本は 8caa44f884db2e06c5ad5eab011870c85463c746。

旧版ファイルの SHA-256

0fdf35a3c9aa36986ec0add8cf4ef9b73eb942aa96331f29159ffa528ced38ab  H3_U4_Recovery951.zip
165117c9710b4ddd9800b2815bff75221d5310d7c52198ec3631b9ea4bb9ad02  H3_U4_Objects950.tar.zst
