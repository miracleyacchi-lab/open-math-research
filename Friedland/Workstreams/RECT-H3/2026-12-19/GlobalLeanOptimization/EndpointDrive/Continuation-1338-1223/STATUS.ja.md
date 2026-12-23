# 長方形H3 2026-12-23 13:38開始分
基準commit eeb24d31324e582e798102db5226436f6132f487、tree ea6f2f1210575b99030a67a858600c75778b3dad。研究branch research/rect-h3-global-lean-plan-20261219 のみ。
最終目標 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3 の無条件完全Lean証明・最終検証・Left to Solve提出。未完成の提出・PRなし、第4版/統合稿/V24/既受理原本固定。
正準root RectangularH3.Backwards107.official_after_fiveM18_1140 : H3Exact ↔ Ends scopeAfterFiveM181140。source eca4ad903998b8defe179a3e533cbb3e2eb696a119eb36e4ffc25785f2176bc1、object 6fb85dc897c87b93314993f38795783a0b9392ca656f94327aef2c5ca1b38ef4、6875 main/11715 companions/frontier0。113cut固定。
Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)。
official_after_fiveM18_iff_direct_boxes1140 : H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 P50) ∧ DirectFiniteRankBoxInputs0711 P50。
p50_direct_boxes_band_mixed_residual_iff1225 は右辺 ↔ DirectUnboundedBandResidual1225 (ScopeRankTopGuard0711 P50) ∧ DirectFiniteMixedResidual1140 P50。実最終同一環境合成は全証人が不足するため未完。旧root再走・99Valid/8396/53k全量移植をしない。箱A全幅hcheck前回受理を維持。新singleton cut/非空性検査なし。
全13葉の原条件、6全称+3箱の圧縮と担当割当は Audit/RESIDUAL-1338.ja.md。D firstAxes、A smallWide、B largeFirst/outer を原論文から照合。全葉の無条件閉鎖は未完。

## F/E V24 §6.12共通補間の実証明・最終供給
今回の中心成果は V24 §6.12 の元巡回多項式行列の実構成から、同じ指定根上の全左核検査を多項式像・最高次数へ直接消費したこと。
RectangularH3.EvenDivisor.cycle_det_two_terms1338（実単一非自明orbitのperm二項）、
cycleBlock_transitive1338、cycle_det_one_orbit1338（実同一orbit、singleton含む）、
cycle_det_factors1338、cycle_component_binomial1338（元行列因数積と各実成分二項）、
cycleWeight_prod1338、cycleHeight_sum1338、cycleHeight_positive1338（元代表で実重み、原次数和）、cycleRoot_pair_coprime1338、cycleRoot_family1338（相異なる半径j+1によるseparable,非零根,実次数）を厳格/公理監査/独立で受理。
paperCyclic_root_roster1338 {l : ℕ} (p : Equiv.Perm(Fin l)) (d : Fin l→ℕ) (hd : ∀ j,0<d j) :
 ∃ (t : Fin (∑ j,d j)→ℂ) (a : ℂ),
 Function.Injective t ∧ (∀ j,t j≠0) ∧ a≠0 ∧
 (paperCyclicMatrix1338 p d).det=C a*∏ j,(X-C(t j))。
原cycle行列固有の指定根、別root-of-unityを代用しない。Mathlibの標準複素代数閉性を正当なimportで使用。
cycle_left_detect1338：一つのorbit座標から全left kernelが決まり、他orbit非特異から0。left_image_of_coordinate_detector1338：その実左核から行列像と左covector消滅のiff。paperCyclic_root_image1338, paperCyclic_full_root_image1338：実detの各根で他orbit非特異（異なる根半径）の実証人、実左核像iffを同じ根全体で供給。
Eの受理済poly_matrix_image_of_simple_root_checks1338（adjugate整除）と cyclic_poly_degree_bound1338（原各列最高次数）を実消費。
RectangularH3.EvenDivisor.paper_cyclic_interpolation1338 {l : ℕ} (p : Equiv.Perm(Fin l)) (d : Fin l→ℕ) (hd : ∀ j,0<d j) :
 ∃ (β : Fin l→ℂ) (t : Fin (∑ j,d j)→ℂ) (ζ : Fin (∑ j,d j)→Fin l→ℂ),
 (∀ j,β j≠0) ∧ Function.Injective t ∧ (∀ i,t i≠0) ∧ (∀ i,ζ i≠0) ∧
 ∀ (f : Fin l→ℂ[X]) (N : ℕ),
 (∀ i,dotProduct (ζ i) (fun j=>(f j).eval (t i))=0) →
 (∀ j,f j=0∨(f j).natDegree<N) →
 ∃ g : Fin l→ℂ[X], (Four.V24.cyclicPolyMatrix1338 p β d).mulVec g=f ∧
 ∀ j,g j≠0→(g j).natDegree+d j<N。
strict2.626s/3233492KiB audit2.647s/3204208、独立K受理、標準3公理。実β/t/ζが区間によって変化しない。正確な型は Verified/Relink/PaperCycleFullInterpolation1338.lean。
E: FourIntervalArithmetic1338、FourCyclicCoefficient1338、FourCyclicCarry1338、FourIntervalCoefficients1338、FourIntervalCarryActual1338、FourCyclicSchedule1338（元π=cyclic shift、∑d=q*l+v）が受理。全区間chainと実root specializationは最終追記。元の実同一rawかつ共有区間のrank、V24 §6.159/160/161の実接続へ使う。一連の実供給をa4全域や半整除全域GridSpanとは数えない。

## A 中央
S3 starless-j/両無しの全g実slot、原H0、Native実guardを受理。Both Nativeの初回K17.013秒停止に対し、同一source/object/strict/audit SHA・first-provider3347一致（86→27 path）で独立K-only11.859s/2169956KiB合格。strict再走なし、K-only metadataを追加封印。
S4 x2_actual_starless_i_collision_full_original_allg1225 原全台帳→same raw full span 正式受理、strict8.805/audit1.938/K7.903s、object56ea98cec8fa8b454f600927971dbe2a0bb53f0da57dff535c856f05903da4a2。S3 J星無し原全台帳 strict10.292/audit2.985合格、K17.005停止、同一SHAのK-only二回目も17.016s/131084KiB replay前停止。第三回同型K再生禁止。構造的に必要な推移依存を次回最短化。S5全原AtlasはこのS3入力不足、長門別、全receiver→GridSpan未完。A小幅外無限枝はReport/SMALLWIDE-PAPER-ROUTE参照。

## B 箱A
前回exact全558幅hcheck固定。元4幾何仮定hHalf/hP/hU/hOther。
RectangularH3.PaperPencil.pencil719_original1338：L,E,r,c,p,g,D0,K:ℚ、L>0,E>L,r>E,0<p≤c,p<E,0≤p−g<L,g>0,cE≤rL,K>0、E²≤K(E−L)L、Er≤KL(r−E)、Er≤K(E−L)(r−E)、D0≥0、1+r(p−g)−cp≤D0≤p(E−L−g)、D0+K(L−(p−g))g≤p(E−p) → False。原V24 7.19 (40) の正しい分母払い。strict3.281s/1799620KiB,audit1.115s,K2.655s。source SHAはMETRICS参照、object7f25a0d94b0e17e88e3784156d7ebd5b0341cdec0cbeb63ba256d972bbef6214。元(33)(40)/P.3実接触データ供給は未完成、hP全称未完。
paper_higher_actual_scalar_slot_index1338：原H任意、hp:p+1≤a,hk:k≤T,cap:(a−1)k≤(a−(p+1))T,hT:T*H≤B,mark:Fin k↪Fin(p+1) から同一canonical Bscalar,原pure marked basis,実spare割当/fiber、各owner 実Fin(m s)×Fin H↪Fin Bを供給。strict2.225/audit1.919/K5.953s、object0aae6f15b41be8525d34ffe21d75932e363e80fdf4ced38f6c84451d901ba6bb。元§7.8の任意H物理slotだけ解消。全record/generic、原(49)(50)共通Z、hU/hOther未完成。
箱Aの数学仮定を旧HIGHER/Case3aの適用外へ無断拡張しない。外部Pタグ条件照合を公式cut数としない。箱B/Cの算術展開はA全称幾何優先。

## C/D/E
C M16実物理520/900（大455＋中65）まで、Plan条件付き受理。未起動残11実票を時間制約により退避し一般出口を優先。M21は0/910 Lean行、29票退避のまま。Grid/Valid未成立で6点消費は未受理。旧5点直接消費を固定。
D §5.5実元辺配分 WidthGroupPairs1338, WidthGroupedDegrees1338, WidthSecureJoin1338, WidthCycleSchedule1338を厳格/audit/K受理。実cycle(l≥2)全高低次数、secured辺、同組禁止。singleton/nativeと全対応Cramer・実hK/hSepは最終追記。既受理2ray再走なし。
E a4 b<10既受理、b≥10の原§6.12–24を共通Fと進める。真全区間chain・実通常/paired rankの正確な結果は最終追記。
制約 Lean4.33.1/Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22秒、K17秒、単一共有lock、MemAvailable4450000KiB床、標準3公理のみ。公式提出・PRなし。

## 13:53実供給追記
D実全辺配分を完了・受理：RectangularH3.WidthStep.width_native_schedule1338 {a r l k:ℕ} (ha:4≤a)(hl:1≤l)(hla:2*l<a)(hk:2≤k)(hR:2*r=a*k+(a-l))(hCap1:2≤l→2*k-1≤r-l ∧ k+1≤r-l)(hCap2:l=1→5≤a ∧ 2*k≤r-1 ∧ k+1≤r-1) から f,g:Fin r→Fin a, H,L:Fin l↪Fin a, sec:Fin l↪Fin r の実原配分、exact degrees（低k/高k+1）、同対応pair無辺、secured matched high incidenceとown low absent、他matched high absent、各辺の両端点相異を実供給。source3579a16ed1a23413211d38676286f41faee77fe7b4c578669a859e04ae64a712 object932e1fc53a40f7a1be4ba6dbe7d55e80992902ed915b0214607953b0aa86fb3c、strict3.889s/2614420、audit1.931s/2540632、K3.868s/2244164。原1302例外算術から全引数供給可能。全例外の実物理hK/hSep/補償と幅step全域は引き続き未供給。
B原共通セル費用受理: paper_shared_quotient_cell_rank1338 (finrank(range actual pair quotient)+finrank(T₁⊓T₂)=finrank V), paper_shared_quotient_cell_cost1338 (finrank V=E,dim T_i=L,dim intersection=2→2L≤E+2かつcodim=E+2−2L), paper_shared_conormal_cell_cost1338 (finrank range literal dual evaluation+dim(A⊓B)=dim A+dim B)。V24 7.50/7.26のB2共有値の一回計上を同じ部分空間で供給。strict2.378/audit1.742/K3.223、標準3公理。source731ca85ac1bef5539bd5a65166d3c835f362a0fbebac74536daee6fdb3099082 object97c2e0723eb91e8f70f215191bda475d87e8bfddae4b23213b62402674d11a2c。原(49)(50)の同一元配置の交差次元・record dominanceは未供給、hU未閉鎖。Owner/Q.3の候補sourceは未起動、再試験なし。
E FourIntervalChainActual1338 原連続全区間chain実受理、実M*g_i=f_i on every original interval with shared X₀, original q,l,v/carry labels → ∀ r<k,x,X₀ r x=0。strict3.341/audit2.222/K6.819、標準3公理。root FullInterpolationと組み合わせた FourActualIntervalInterpolation1338 はstrict/audit成功、K17.013秒/206520KiB読込段階停止。exact-source K-only結果は最終追記。元実区間の左核検査→全列零の最終共通定理はKまで受理して初めて完成。いずれにせよ §6.14–24, §6.159–161 の実接配置・元速度商・全標点同時条件→GridSpan は未供給。
C最終停止：M16物理520/900、旧65+新455（大455/630、中65/180、他未供給）、0/4全Witness。新受理9（Plan含む） strict46.627s/audit18.069s/K78.725s、残11実票＋SixConsumer1退避。M21 29票未再開。外部実データ保持のみを公式証明とはしない。一般候補は未検証で退避。
D最終 CommonRowRank1338 / ActiveRow1338 受理。common_exception_rows1338 は元Finのinc/s/low/sec、高row容量、低B1減容量、非入射secured条件から同じv : WidthRaw E A (Unit⊕B) C→ℂに全高rowMatrix全射と全低(fromCols rowMatrix securedYColumn)全射を同時供給。strict2.451/audit1.972/K3.771、標準3。元全Fin配分＋共通row rankは実受理。PhysicalResidual/HighKernel は型/警告不足で未受理、全対応の実hK/hSepと補償は残る。

最終E K-only: 元LP順序と実first-provider一致を保持し不要3失敗stageのみ除去、source/object/Strict/Audit SHAを固定。最初のPATH誤りはK実再生未起動（0.039s）。正規PATHの独立K-only一度は17.046s/771124KiB停止。したがって FourActualIntervalInterpolation1338 はstrict/audit合格のみ、独立K未受理のまま。同形再走禁止、次回は実root witnessと原chainの最小依存モジュール分割（原型維持）を比較する。K停止は数学的反例ではない。同一実指定根・一般補間（F）と原全区間chain（E）は既に別々に独立受理であり再証明しない。今回のa4全域/hHalf全域は未完成。新公式cut増分0、全13葉閉鎖増分0。

## 最終実区間定理の正確な型（strict/auditのみ、K未受理）
theorem actual_interval_interpolation1338 {l q v k J : ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hBefore:(J-1)*(q*l+v)<k*l) (hCover:k*l≤J*(q*l+v)) :
    ∃ (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ),
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ X₀:ℕ→Fin l→ℂ,
        (∀ i, i<J → ∀ u:Fin (q*l+v),
          dotProduct (ζ u) (fun x=>(intervalPoly1338 X₀ ((i*(q*l+v))/l)
            (intervalWidth1338 l (i*(q*l+v)) (min ((i+1)*(q*l+v)) (k*l))) x).eval (t u))=0) →
        ∀ r, r<k → ∀ x, X₀ r x=0 := by
EのFourP50V24Budgets1302 も厳格/公理監査/K受理し、元b≥10偶・均衡奇・paired三分岐の算術を実P50から供給した。§6.12/13の原全区間検査の完全接続はstrict/audit-onlyなので次回の正確な独立Kの構造分割が必要。最終Kの低RSS停止に対し同一source/object/strict/auditの正規K-onlyを実施済、第三回同形再走禁止。
今回の新規無条件GridSpan 0、新規公式切断0、13葉全域閉鎖0。実証拠の削減は元周期の全根+左image+区間係数/chain、native width配分+共通row ranks、S4全原入力、M16物理行455追加、P/U原算術・共有費用/実slot。条件付き定理と完成の区別を維持。公式rootはP50のまま。
13:55 JST停止。すべての受理証拠を封印し、最終実測と失敗/未起動はOperations/MEASURED-SUMMARY.txt、TICKET-STATUS-1338.json。

最終の実測：49対の受理票（48 dispatcher accepted、1 exact same-object K-only accepted）、47未受理試行。strict合計185.234秒（最大3347176KiB）、監査100.142秒（最大3204208KiB）、独立309.529秒（最大3032096KiB）。初回から最後まで実wall875.235秒、単一lock保持イベント和819.366秒、外部待機イベント和29.076秒。受理票数を全H3の証明率に換算しない。Cの退避票はlane報告に記録、親finalizerの追加withdraw0。今回新無条件領域GridSpanなし、P50公式cut0。共有実補間の原証明と実全区間連鎖は独立に受理されたため、最終結合Kの構造的最短経路だけが残る。その後に原物理幾何の入力を供給する。
