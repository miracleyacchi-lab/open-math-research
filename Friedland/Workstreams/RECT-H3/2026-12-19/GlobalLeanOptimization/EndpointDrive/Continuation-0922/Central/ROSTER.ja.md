# 0922 中央X.2：原重み・実Next・元補償

既受理の0857幾何と番号付き重みの選択は再検証していない。

- `RectangularH3.X2.actual_next_cancel_of_given_weights0922`（X2Roster0922-0001.tar.gz）：既に選択された独立な実Horner列重みwを変えず、各wを元係数ラベルに零延長したspanを実UiのNext交差に採用。同じFで `(Next.mkQ.comp J).ker = span(range (fun i => Sum.elim (w i) 0))`、`Next=span(range(y ∘ pn))`、`P.comp J=Y`、`(Out.mkQ.comp J).ker=Kill`。もとの互いに素な埋込p,pnにliteral yを置き、全番号i・元第二座標lで `(∑ j,w i j * y (p (.inl j)) l) + (∑ j,v i j * y (pn j) l)=0` を同時に供給。これは商上の消滅だけではない。元の重み所属hWを外部から仮定しない。Ui射影と次元、Next/Outの予算、選択済みwの独立、指定Yの全射が入力。厳格2.830秒（2425056 KiB）・独立4.604秒（2096408 KiB）。
- `RectangularH3.X2.onto_with_unchanged_basic_projection0922`：基本表を変えず、固定基本空間の補空間の基底を未使用Tへ埋め、厳密な `finrank V ≤ finrank (span (range basic)) + card T` の下で指定基本表を読む全射を供給。厳格2.300秒・独立は受理票。
- `RectangularH3.X2.actual_horner_sample_span0922`：抽出関数とFin番地により、相異なる元基本節点におけるHornerサンプルのspan＝指定係数列のspan。上記予算の検査で別のHorner表へ移す必要はない。厳格2.612秒・独立4.787秒。
- `RectangularH3.X2.physical_short_history_inverse0922` / `physical_long_history_inverse0922`：同じ原色・回転・節点、短／長の正確なモーメント行で、同じ出力なら前のh、余りy、全局所係数Xが一致。短ではprefix/tailの分離、長では追加節点を含む元Vandermonde行を用いる。後向き端点から履歴上界を導くための実条件。厳格2.410秒、独立4.885秒。直前三モジュールは X2Roster0922-0002.tar.gz。
- 上の幾何は全ロスター・長枝の実 `hLead` をまだ供給しない。残る正確な量化は、共通の物理Dの全保持列に対し `LinearIndependent ℂ (TensorProduct.map LinearMap.id Del.mkQ ∘ actualReceiverEquiv0134.symm ∘ primaryColumn0134 D w ws)`。必要な全区間の連結、終端での正確な核次元とその(71)/(72)正規化元行列への同値・非零小行列が未成立。短枝の既受理hLeadは長枝には用いない。
- V24 p.380 §8.51 の例外領域の元議論は H0+B′⊗ℂ^ℓ=top を V/B′ 上の Lemma 8.5 `K≤n` で供給するもの。箱条件だけで全域を置換するとは限らない。実箱証拠を得た枝には0857 hEx、その他は同じH0上の商全射を供給し、全Hall/Radoに渡す必要がある。
- 新規無条件GridSpan・公式除外 0。Lean4.33.1と現行Mathlib固定、共有ロック厳格22／独立17、許容3公理。研究ブランチへの保存はrootが実施。公式提出なし。
- `RectangularH3.X2.actual_wrap_prefix_output0922`：真の長い巻き戻りステップで指定の縮小prefix上の全出力を実現する。原節点に最終節点を足したVandermonde解・同じπ/color/owner上に実入力h・局所X・尾座標yを構成し、原prefixとtailの支持を同時に証明。0453/0857既受理短ステップの存在、0922短長の逆一意性と対をなす。厳格2.380、独立4.834秒。
- `RectangularH3.X2.actual_next_cancel_with_prescribed_horner0922`：同じ既選択のw、D,s,Cbのまま、元のp,pnの物理配置でhYとhCancelを同時に証明し、p,pnの範囲外の元表y₀を文字通り保持。残る入力は元のp/pn、Uiの予算と実射影条件、および `finrank V ≤ finrank(span(range (fun i : Fin (card (Fin m)) => Cb i.val))) + card T`。上の正確なCb-span等号で算術/実貢献を照合する。厳格2.679、独立5.039秒。
- 上記2モジュールは `X2Roster0922-0003.tar.gz`。
- `RectangularH3.X2.actual_next_cancel_with_full_horner_table0922`：原基本点で指定Cbのspanが全射であるとき、同じ指定Horner多項式を追加評価点も含む**全ての**元pラベルに指定し、変更せずに実射影・実Next核・全hCancelを構成する。基本点の外に任意のYを割り当てて通常行を失わない。p,pn外のy₀を保持。厳格2.701秒/2432604 KiB、監査2.207秒、独立5.265秒/2108220 KiB。証跡 `X2Roster0922-0004.tar.gz`。
