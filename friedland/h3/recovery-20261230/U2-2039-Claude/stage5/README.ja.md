# U2 第5段：R を after1326 まで無条件に縮める

## 結果（すべて公理3つのみ、厳格設定でコンパイル、leanchecker 済み）
- `RectangularH3.ClaudeU2.r1324closed : secondPort1113 (after1267 S) ↔ secondPort1113 (after1324 S)`
  第4段の g01 を JoinedClaudeB へ移送し、`r1324 g01` として仮定を外した。
- `RectangularH3.ClaudeU2.r1325 : secondPort1113 (after1267 S) ↔ secondPort1113 (after1325 S)`
  `after1325 S = rest1160 band1325 (after1324 S)`。band1325 は U2 パッケージで証明済みなのに
  範囲から外していなかった次の定理の和（grid1325）。
  - V24 §7.54–7.55: five98（a=5, b≥98）、sixMiddle、sixComplete55、sixLarge1316（a=6）、
    sevenMiddle、allSevenExtra と BlockZ.sevenZ（a=7）、upper55U2（a≥8）
  - ThirdV.third57（a≥12, b≥57, L≤3d, E≤3b）
  - SmallWClipped.integrated（8≤a≤11, b≥57, 4L≤3E, E≤3b, a=8 なら 3E≤ab）
- `RectangularH3.ClaudeU2.r1326 : secondPort1113 (after1267 S) ↔ secondPort1113 (after1326 S)`
  `after1326 S = rest1160 bandModel (after1325 S)`。bandModel は既存のモデル供給
  （precut1063, owner1085, starModel1104, multiModel1110）と閉じる道具（ratio1063 または flex1084）
  の存在条件。全ての b で成り立つ一様な帯なので、列挙は不要（gridModel、ClaudeBandModel）。
- `VerifyR1326.verifyR1326` で、完全修飾名から型を組み直して一致を確認。

## 現在の正確な残り
`RectangularH3.Reduction980.secondPort1113 (RectangularH3.ClaudeU2.after1326 S)`、
S = trim1112 (tail1098 bounds1086 region1086 further1094)。

## 残りの見取り図（records/census_after1326.csv、上からの評価）
census_after1326.py は主な算術条件だけを Python で再現した上界で、12個の否定条件、pencil、
base1030、before1241 系、usableStrongZ、ready1241 は入れていない。従って実際の残りはこれより少ない。
a≤11 は b<400、12≤a≤24 は b<120 で数えた。bandModel 適用後の件数（zone は d と b の関係）:

| a | d≥b−1（hi） | b−a+2≤d≤b−2（mid） | d<b−a+2（lo） |
|---|---|---|---|
| 5 | 28225 | 310 | 2836 |
| 6 | 56682 | 108 | 240 |
| 7 | 63032 | 75 | 64 |
| 8 | 23331 | 167 | 1381 |
| 9–11 | 約1100ずつ | 約250ずつ | 約1000ずつ |
| 12–24 | 600〜1000 | 300〜600 | 240〜420 |

構造上分かっていること（Lean の定義から読める）:
- b≥25000 で残り得るのは a=5,6,7,8 だけ（afterStrongZ の leftZ が a∈{5,…,8} を要求）。
  a≥9 の残りは b<25000 の有限集合。
- b≥25000 の残りは a=5 で 5d>4b+8（rem5Z、last1263）、a=6 で d>1.1688L、a=7 で 50E>129b、
  a=8 で E>2.81b。いずれも d≥b−1 付近の高欠損で、第三辺は t=c−L が中央（5≤t≤L−6）。
- 高欠損の中央域は V24 第8章 補遺〜補遺九（第8.34〜8.122節）と付録 T, U, V の範囲で、論文自身の
  整数計算は a=25〜163 だけで約6.9億点（第24版補遺 X.4）。既存の Lean にはこの部分の形式化がない。
- mid の a=5 の2本の対角線（d=b−3, b−2）は無限に続くが、§6.110 のモデルがあれば単一比
  （p≤b）で閉じる（b<800 と 25000≤b<25100 で全件確認、数値のみ）。

## 残りに必要な作業の見積り
1. §6.110（d≥b−a+2 のモデル）: 既存の owner47/actual47 は u=a−3 専用で、自由行 A₀=a−3−u を扱う
   議論（K_ij=−(v_i+v_j) と座標の割当て）を新たに形式化する必要がある。数千行規模。
2. 第8章の中央域（補題8.5, 8.7, 定理X.2 と第8.36〜8.70節）: 一般の階数補題と二つの行き先への分割。
   数万行規模の形式化と、付録 T, U, V の整数検査の Lean 化が必要。
3. 有限部分の個別処理: 第4段の証明書方式（ClaudeGaleFrame）で1形式ずつ閉じられるが、
   一形式あたり数分の検査で、上界の件数（b≤40 だけで約1.3万）には全体の一般論が要る。

## ファイル
- lean/: ClaudeR1325, ClaudeR1326, VerifyR1326（small＋結合環境）, ClaudeBandModel（main）
- join/: ClaudeJoinB/C/D.lean と run スクリプト（B: g01, C: §7.54–7.55 の定理, D: gridModel）
- objects/: JoinedClaudeB/C/D.olean.zst（zstd -d で復元、SHA256SUMS で確認）
- records/: 移送ログ（MISMATCH 0）, コンパイルログ, leanchecker ログ, census_after1326.csv.zst と要約
- tools/: mk4.sh, chk4.sh, mk.sh, census_after1326.py

## 再現
1. 第3段の JoinedClaudeA を復元。第4段の g01 系を main 系統でコンパイル。
2. build6 で ClaudeBandModel（main）。
3. join/runB.sh → runC.sh → runD.sh（それぞれ前段の Joined を土台にする）。
4. small 系統で ClaudeR1325 → ClaudeR1326 → VerifyR1326（LEAN_PATH に build4 と join）。
5. leanchecker -v で JoinedClaudeB, JoinedClaudeC, JoinedClaudeD, ClaudeR1325, ClaudeR1326, VerifyR1326,
   ClaudeBandModel。

## 復元後の olean の SHA-256
- JoinedClaudeB.olean afb926d641eafc5353e78af731b3e377d659b7eb7ace122e82df619375323378
- JoinedClaudeC.olean 8e5154064e902d724ba72f390b942a7027cf2c406e2dc0aa024f22cdf9fda0c0
- JoinedClaudeD.olean e453d8ea9bc28c851bab3104196bff7426375d86005be11a06a7afc78d86d29c

## 独立検査の所要（records/check.times）
JoinedClaudeB 240秒、JoinedClaudeC 1725秒、JoinedClaudeD 10秒、ClaudeR1325 7秒、ClaudeR1326 6秒、
VerifyR1326 5秒、ClaudeBandModel 26秒。いずれも rc=0、replaying あり、error/sorryAx/warning/ofReduce/trustCompiler なし。
