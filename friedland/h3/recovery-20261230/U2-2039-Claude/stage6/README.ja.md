# U2 第6段：第6.110節の調査結果と一般補題

この段で残余は縮んでいない。`secondPort1113 (after1326 S)` は未解決のまま。
以下は、第6.110節を最優先で進めた結果わかったことと、保存した一般補題である。

## 1. ソースの探索結果
- owner47、actual47、select47 は olean しかない。Lean の宣言としては、上流の
  `U2AllActualOwnerPlanesFromTheOneNativeDependentFibrePrecut1225R11`（Owner47 が import）と
  `U2EveryTrueOwnerInTheSmallDefectGroupUsesOnePhysicalEigenbasisAndTheSameCompleteRowBankDec25`
  （Actual47 が import）を包む薄い定理である。
- 探索した範囲: リモート20枝のファイル名と `git grep`（定理名で検索）、復旧ZIP
  （H3_Proofs65, H3_Joined65, H3_RuntimePatch65, H3_U2_Senders1011, H3_Join992_U2_996,
  H3_FC_Root979, H3_Reduction993, u4 系）、env65 の tar.zst。
- 見つかったのは origin/plan にある後者（Dec25）のソースだけ。Precut1225R11、Owner47、Actual47、
  原始周期定理（CanonicalU2…Dec26）のソースはどこにもない。

## 2. 数学的にわかったこと（すべて定義と数値で確認）
1. d=b−a+2（自由行なし、A₀=0）では E=L+d=2b となり E%b=0。hard（RootPortSecond198 の仮定）で
   最初から除外される。従って a=5 の d=b−3 族は残余に入っていない。
2. 残余の mid（b−a+2<d≤b−2）は全件 A₀=d−(b−a+2)≥1（census_after1326 で確認、例外0件）。
   a=5 の mid は d=b−2 だけ。どれも第6.110節の自由行が必要。
3. actual47 は A₀=0 専用の実現定理で、結論は「∃x y, GaleDirect」だけ。核と抽象座標の対応は外に出ない。
   - 自由行を θ=0 で足す「詰め物」なら a′=a−A₀ の群から a の群が作れる（核の追加列が消える）。
     ただし1行あたり容量が A₀ 減り、右端では足りない。a=5, d=b−2 では必要な比が 1/2−1/b 以上、
     得られる比が約 1/2−1.25/b。
   - θ≠0 の本来の自由行では、核が a′ の核の上のグラフになる（論文 §6.93 と一致）。ただしこれを使うには
     実現した核の R₀ 成分を制御する必要があり、actual47 の型からは取り出せない。
   - 結論: 第6.110節には新しい明示的な実現（対 → 消滅形式の座標 (R₀,Q,c) → 核）と、§6.110 の階数評価
     （K_ij=−(v_i+v_j) と自由座標の割当て）の両方を Lean で書く必要がある。direct1063 の独立代表は再利用できる。
4. Cor 6.60（`Gale.grid_of_gale_variable_period1225` が既存）を既存モデルと組み合わせた帯 bandPart は、
   モデルはあるが単一比も flex もない6759形式のどれも閉じない（全件で分割の動的計画法を実行）。
   右端では群の点数が b を超える必要がある（形式01の G13 が30点だったのと同じ事情）。
5. 第8章の中央域（高欠損と、論文自身の扱いでは a=5, d=b−2, b>18 も）は第8.58〜8.70節の論証による。
   そこでは ε, η→0 の退化で非零小行列式を保つ議論、1の3乗根を対角に置く巡回移動、補題8.10 の補間を使う。
   Lean には、この種の極限議論の枠組みがまだない。

## 3. 保存した一般補題（厳格設定でコンパイル、leanchecker rc=0、公理3つ）
- ClaudeEdge: 4つのモデル供給（precut1063, owner1085(precut1083), starModel1104(precut1103),
  multiModel1110(precut1109)）を `d+a≤b+2` まで広げた版 `model1063e, owner1085e, starModel1104e,
  multiModel1110e`。証明は原本の写しで、変更は仮定1か所（使い道は H+1≤b だけ）。
- ClaudeBandEdge: `gridEdge : Strict a b c → bandEdge a b c → GridSpan a b c (expected a b c)`。
- ClaudeBandPart: `gridPartOf`（Model1063 と r の分割から GridSpan）、
  `gridPart : Strict a b c → bandPart a b c → GridSpan …`。
dot の FA・FB で、境界対角や分割を使う場面があれば利用できる。

## 4. 残りの作業の構成（逆算）
- 無限域（b≥25000, a=5〜8）はすべて中央域。第8章の極限議論の Lean 化が必須。
- a=5 の d=b−2 対角には、第6.110節（自由行の明示的実現＋階数評価）と単一比（p≤b）の組で閉じる道もある。
  単一比は b<800 と 25000≤b<25100 の全件で存在を確認したが、数値上の確認だけ。
- 有限残余（a≥9 は b<25000）は上界で数十万件あり、個別の証明書では足りない。
  一般論で大部分を除いた後の端点に限って、ClaudeGale の証明書方式を使う。
