# 担当E 13:02継続（V24 a4）
基準P50 scopeAfterFiveM181140。c15,c17両実GridSpan/Validは固定し再検証しない。旧四軸 OOM経路・全148未回収依存は復元しない。今回の最小目標は b<10 の旧分類を正準P50のrank-top葉に直接消費して全称化、およびV24 §6.8補題6.11の実商openをF §6.157と共用（k<b枝）。
## b<10
FourSmallTopReplay1302：P50ScopeOnlyを輸入し旧受理four_p42_small_top1015の定理型と証明項から実使用定数のみを選択、既受理x2Replay1015のLean.addDeclによりカーネル検査しtype/value一致を確認。旧source/object不変。大きい通常import不使用。r0 missing no_second_deficit_after_g29_and_d2_both_0203、r1 missing D2P34Candidates0027（環境依存で数学的反証ではない）。追加受理原物を選んだr2のみ継続。対象候補のlive判定は不要。最終SmallGrid/FourSmallGrid1302.lean は分類入力を供給して既受理二Gridを直接消費する、未受理。
## V24 §6.11
旧PowerPair（根評価から係数抽出）未受理型失敗。現行はMathlib det_vandermonde_ne_zero_iff を利用し、より短い実mark行単射へ置換。
PaperPencil-r1/FourV24PencilCorrection1225.lean がstrict/audit/K合格：任意の実Pencil行列P・固定pivot eに対し
- pencilCorrection_kernel1225 : P *ᵥ pencilCorrection1225 P e z=0
- pencilCorrection_fixed1225 (hz:P*ᵥz=0) : pencilCorrection1225 P e z=(P.submatrix id e).det • z
- pencilCorrection_map1225 (f:K→+*L) : (fun j=>f (pencilCorrection1225 P e z j))=pencilCorrection1225 (P.map f) e (fun j=>f(z j))
P0でdet=1の局所実現、全Pに対する多項式核保持、同一原P評価の読戻し。object2c7d692fb616b19c79bbdad696bd8cf219d1259d1e3dc6e21c08394e6b6ddcb3、source12e3b73b2ccecc6731cf28b78d3bab65d8104a7aed43147c1a569e91e998d672。標準公理。単独では一般商証人ではない。
NativeFrame: roster Fin(k+2) ⊕ (Fin(b−k−1)×Fin2)、同一P0に対する実pairMatrix。power部はVandermonde転置、余り座標は各2傾きの2×2。初回はsimp/rw局所型差のみ、r1修正。
Generic: correctedYをMvPolynomial全生P上で保持、generic_surjective/injectiveを同一変数上に適用。range=ker は実算術Fintype.card I+k=2*bを消費。BaseActual: P0の射影全射、pencil核、det1を供給して独立性とGenericを実消費予定。未受理源。
13:12: PaperPencil-r3/FourV24PencilBase1225 strict2.992s/2579340 KiB audit2.242/2545416 K4.014/2245368 合格。base_pencil_power_kernel1225、base_pencil_extra_kernel1225、base_pencil_pivot_det1225 の実行列/固定pivot。object a5b75a185c23d5ff345b79c198d415c947fb0024753a4af6c494d3cf57416226。PaperNative-r2/FourPencilNativeFrame1302 strict3.341/2602540 audit2.132/2548008 K3.087/2247728 合格：pencilSlope_inj1302、base_pencil_pair_injective1302 {b k} (h:k<b) : Function.Injective (pairMatrix1302 pencilSlope1302 (pencilY1302 h)).mulVec。旧PowerPair根評価手書き経路は不要。Cramer核補正の実測strict2.906s/2574776 audit2.064/2542976 K3.169/2242972。すべて標準3公理。Generic consumer投入済。
13:13 PaperGeneric-r2/FourPencilGeneric1302 strict3.540s/2596008KiB audit2.110/2553048 K5.932/2253924 合格、object b5057dfe94855a74a5fe223e37e5167a32988b94fcf170ed6d8fc1964b85838e。pairFrame_range_ker1302 (hcard : Fintype.card I+k=2*b) (hP : Function.Surjective P.mulVec) (hM : Function.Injective (pairMatrix1302 t y).mulVec) (hK : ∀ i, pairPencil1302 P (t i)*ᵥy i=0) : LinearMap.range (pairMatrix1302 t y).mulVecLin=LinearMap.ker P.mulVecLin。
pencil_generic_of_base1302 {P0,e,t,y0,hcard,hP,hI,hK,hD}: 同じ全行列PのMvPolynomial変数PCoords1302 b k上で、補正核行列のexact評価、元base rankと独立性から共通非零openを実消費。条件付きのbase witnessは次のBaseActualで実供給予定。単なる局所多項式非零から同時成立を仮定していない。
13:16 **補題6.11 k<bの原実商Generic完成** PaperBase-r1/FourPencilBaseActual1302.lean: generic_pencil_real_pair_frame_roster1302 {b k:ℕ} (h:k<b) : Contact.Generic (fun z:PCoords1302 b k→ℂ => ∃ y:PencilRoster1302 b k→Fin b→ℂ, Function.Injective pencilSlope1302 ∧ Function.Surjective (rawP1302 z).mulVec ∧ Function.Injective (pairMatrix1302 pencilSlope1302 y).mulVec ∧ LinearMap.range (pairMatrix1302 pencilSlope1302 y).mulVecLin=LinearMap.ker (rawP1302 z).mulVecLin)。PCoords はFin k×(Fin2×Fin b)、rawP の全成分は自由。同じ原変数空間上で他のGeneric openと.andして.nonemptyを実消費できる。strict2.957s/2582644 audit2.122/2553580 K6.089/2253972、object be47628accb94ca472d05590cd8f2a43f36a36158cd0a80945cc55e2dcb769bf、source59fc1d276574d6d8590b8cd3faba8e959a691f0a93902b54e786974d6b5e7d0c。担当Fへ共有済。無条件GridSpanではなく、V24 §6.14/6.157が必要とする無条件幾何入力。Fin n再添字の直接消費源も投入済。
13:17 PaperArith/FourP50Long1225 accepted: four_p50_long1225 (Strict 4 b c) (scopeAfterFiveM181140 4 b c) : b+3≤c。旧Spare実cutをP50の実List NoHitから直接消費。PaperArith/FourV24Budget1225 accepted: rank_bounds1225とexact_budget1225、偶数長枝の正確なD,k,l容量。P50 b≥10ではfourShortShift2253の実cutを追加で消費してb+4≤cを得るPaperConsumer/FourP50V24Budgets1302.lean（偶数・均衡奇数・paired oddの3分類）、OddBudget待ち。幾何全称の解消は未。
13:19 b<10旧分類 exact replay r3 はD2Live個別旧受理証明も再利用したが、実依存p30_second_exact_five_2342が未供給。これは旧P38双方向分類の逆向きlive証明が証明項に含まれるためであり、数学的障害ではない。以後この旧閉包の追加探索を停止。親承認の限定代替SmallDirect/FourSmallGridDirect1302.lean は旧受理FourP42FirstExcess1015 objectの通常import、P43〜50の16追加Scope/Hit定義のみexact replay、既受理c15/c17二実証人を直接消費。旧P40/ScopeOnly全rootは再importしない。Target/GaleCells/GaleBlocks/ContactColumns/GaleUniformPeriod2258/GalePeriodTransport2258/PaperGaleCompleteRows1920/OddSecondOverlap1000の重複LP先頭object SHA一致確認。資源停止なら再試行禁止。
13:20 **P50小幅a4全称の実出口合格** SmallDirect/FourSmallGridDirect1302.lean:
RectangularH3.Backwards107.four_p50_small_grid_direct1302 {b c : ℕ} (hs : Strict 4 b c) (hp : scopeAfterFiveM181140 4 b c) (htop : c=smallRankHigh0225 4 b (expected 4 b c)) (hb : b<10) : GridSpan 4 b c (expected 4 b c)。
旧P42分類と二実Gridを実消費。P50→P42祖先を正確な8 afterHit projectionで供給、非空性を余分に要求していない。strict4.849s/3437164KiB、audit2.752s/3401832KiB、K10.512s/3089508KiB、標準3公理のみ、-M3350変更無し。旧P42分類の大規模exact再リンクは不要となり停止。旧combined OOMルートは再走なし。全a4のb≥10幾何出口と、公式全体の小欠損入力は未。公式cut増分0（新方針の葉全称）。
13:21 Fin nの実再添字も合格：PaperFin/FourPencilFinActual1302.lean
RectangularH3.Four.V24.generic_pencil_real_pair_frame1302 {b k : ℕ} (h:k<b) :
Contact.Generic (fun z : PCoords1302 b k→ℂ =>
  ∃ t : Fin (2*b-k)→ℂ, ∃ y : Fin (2*b-k)→Fin b→ℂ,
    Function.Injective t ∧ Function.Surjective (rawP1302 z).mulVec ∧
    Function.Injective (pairMatrix1302 t y).mulVec ∧
    LinearMap.range (pairMatrix1302 t y).mulVecLin=LinearMap.ker (rawP1302 z).mulVecLin)。
strict2.647s/2583740 audit2.047/2553628 K5.963/2254356、object cae16eebf6a17cd170ecdbf34792e9c8353740ef7230a2dd6dfe6b7eac67fd67。既受理原実商の同じt,y,Pを有限列等価で読み戻すだけで幾何を再証明しない。Fへ共有完了。
## 今回の終了・次回の証明義務
親の優先配分に従い、13:21時点の10受理を確定。未起動のFourP50V24Budgets1302（P50 b≥10のb≥4 threshold・3分岐容量への実消費）とFourV24DifferenceJet1225は保存し退避。次に実行すべき範囲はa4 b≥10の原幾何、§6.12の真の接行列一次摂動・両方向同時rank-open、§6.14の通常2行とD差商の具体的独立代表、§6.24の不均衡δ追加行。今回受理済みの§6.11の任意自由P・rank-open→原積核frameを正確に消費する。b<10全称と旧c15/c17 Grid/Validの再検証、未使用D2 reverse proof復元、正余りを許さない一様Galeの再走、個別証人探索は不要。公式cutは追加しない。公式最終H3Exactは未完。
