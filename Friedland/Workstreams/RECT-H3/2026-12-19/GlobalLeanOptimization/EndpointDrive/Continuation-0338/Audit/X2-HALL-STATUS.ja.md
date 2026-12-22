# 中央X.2・実Hall（0338）

本分の検証は root の単一dispatcher（strict/audit 22s、K 17s、-j1 -M3350、メモリ床4450000 KiB、許容3公理）のみ。以下6件のsource/oleanは各受理票SHA一致。局所証人を同じraw座標環に戻しているが、全所有者の同時実現とは区別する。

| stage / module | 実消費する定理・今回供給した内容 | strict / audit / K（秒） |
|---|---|---|
| BankR2/X2OrdinaryBankWitness0338 | x2_ordinary_bank_witness0338：実floorのhD/hDout、三相異なる元ラベルu/next/outの下、全owner実階数と二つのペア和⊤、交差のdisjointnessを持つ原ambient xの存在 |2.699/1.621/8.456|
| Orbit/X2MixedNativeOrbit0338 | x2_mixed_owner_assignment_action0338：mixed Option starを元のeffective anchorで扱う（noneに架空の追加点を置かない）。原選択列のsource detとframeの一致、再ラベル時にraw ambient維持 |2.810/1.641/8.240|
| NativeHInvR2/X2MixedNativeHInv0338 | x2_mixed_native_chart_orbit0338、x2_mixed_native_hInv0338：全mixed chartの実軌道同変性、実source・傾き・native pivot/kerを含むGuard不変性。非空性そのものとは別 |2.763/1.846/10.005|
| NoneSelected/X2OrdinaryNoneSelectedWitness0338 | x2_ordinary_none_selected_witness0338：実floor, 実WP空, 元e, 実基本/受け手寸法, 選択S↪Bから同じ原raw上のY選択列単射の存在（抽象hYの仮定を除去） |2.680/1.557/8.311|
| PointedSelected/X2OrdinaryPointedSelectedWitness0338 | x2_ordinary_pointed_selected_witness0338：実source seed条件下の同じ原raw上のpointed型選択Y単射の存在 |2.997/1.904/11.180|
| PointedSourceR3/X2PointedSourceExplicit0338 | x2_pointed_source_explicit0338：q:D↪A,p:(A⊕D)↪B,star:T,e:F≃A⊕(D⊕U)⊕Eの下で明示疎グラフによる実source seed det非零。先頭傾き1・尾部2・逆対角により基本/標識を分離し元sourceを完成。抽象hSeed/hDis不要 |2.901/1.530/8.918|

## 残存正確な義務

pointed sourceのD≤A, A+D≤Bは実floor-marked予算とneighborの関係から導く必要（後者はremainderだけでは出ない）。普通none/pointedの元選択列非零を共通raw上のGeneric因子にする。全所有者のY単射とsource det、native Ytopを同じrawに供給し、literal slope/Ztopの非零因子・実native kernel一致からmixed Generic Guardを実消費する。native hInvは受理したが、Generic Guardの非空性をhInvから推論しない。固定Ui・元77・原ambient・rawと同じpivot/SYを維持する。

特別starless jの実選択射影、同じUg/Uiと補償受け手の銀行、原ラベルを維持したframeとhLocalの供給。pointed-g marked stripe及びsecondaryは共同担当。実dp,Npの元(77)の行用出力、共通傾きguard、実diag/off/read/local/dGuard、非基本列、carry、例外、全Hall/augmented profileの同一raw供給がさらに必要。真のM,d,Lの h0 : eval 0 (d*M.det)≠0、hRead : ∀x,(∀i,x i≠0)→eval x d≠0→M.map(eval x)=eval x d • L x を未供給。既存row denominatorの論理補題のみでは実行列の仮定を供給しない。実Rado全体、短枝無条件GridSpan、Valid、公式cutはいずれも新規なし。


## 18:54:44 UTC 追加実受理
MixedActualLocalR2/X2MixedActualLocalSeed0338 `RectangularH3.X2.x2_mixed_actual_local_seed0338` は個別uについて元floor・三相異なる実ラベル・実card(hA,hO,hM)・none→IsEmpty WP・card WP≤card W, card W+card WP≤card B の下で
`∃ t : Raw→ℂ, Function.Injective (Y.map (eval t)).mulVecLin ∧ (x2MixedOwnerSource0338 (fun j=>t (.inr ⟨u,j⟩)) (star u) (e u)).det≠0`
を供給する。pointed/none双方の実sourceと全Yを同一点に実現した。抽象hSeed/hY入力なし。局所all-columnの証明であり、全owner同時Generic、全Hall供給とは別。strict3.111s/2471796KiB audit1.589s/2415812KiB K8.935s/2132532KiB、すべてexit0、許容3公理。source SHA b0c8e814a96dde293dfb15c28fc7a502fafe39476cb3cadee06ce1e99af9373a、object SHA 5c76404be6b1a49c71e9a0d40f2f1b7c8535460651946a74b7fe1123bdf6aa80。receipt四点SHA一致確認。以上7 paired。

## 次回の最短消費（未受理ソースは候補）
MixedOwnerKernel は実frame rangeと原Wのkernel一致、MixedSourcePoly は同じraw source determinantの多項式read、MixedYOpen は実Yの個別非零小行列から共通Generic、MixedSourceOpen は同一rawでの全det因子。MixedActualFullYSourceOpen は上記局所実source+Y seedを全ownerの同一raw非零積に実消費する候補。MixedPivotOpen はliteral slope,Zの実seedと固定SYのYtop実証人からmixed pivot Genericへ。MixedChartKernel/MixedGeneric/MixedGenericFloor はactual rank-openとこれら因子を同一rawで実消費する候補。星無しjはStarlessBanks/FixedThreeBanks→StarlessLiteral/StarlessRawOpen。これらは各受理票によってのみ受理に更新する。未起動・未受理は数学的に未証明と同一視しない。

## 18:56:48 UTC 追加実受理
MixedSourcePoly/X2MixedOwnerSourcePoly0338 の `x2_mixed_owner_source_poly_read0338 (v : Slot→MvPolynomial σ K) (star : Option T) (e : F≃A⊕(D⊕U)⊕E) (t : σ→K) : (x2MixedOwnerSourcePoly0338 v star e).map (eval t) = x2MixedOwnerSource0338 (eval t ∘ v) star e`。元mixed rawのsource det読戻しを実証明。noneのanchorとpointed star slopeを同じ定義のeffective条件で維持。strict2.431s/2443092KiB audit1.639/2401324 K8.576/2117068、すべてexit0、標準3。src20821bfb83155973035a8e7eca5544bed110973f839c4db8d68cda5351f7e92c obj5b4a0a7f87666c48b3f9ba340ad88cd7ba3b8df5da2ccce47a3760a92bbecffa。4ファイルreceipt一致。8 paired。
MixedOwnerKernel R1 strict exit1 (unused section [Fintype N] warningAsError)、定理名audit表示には標準3のみだが受理なし。R2は明示omitを追加しキュー中。MixedSourceOpen用の消費ticket提出済み（raw det factors）。全Generic未受理。
18:57:36 UTC MixedOwnerKernel R2はdoc comment直後のomit構文順によりstrict停止。両論理宣言の公理表示は標準3だが受理はなし。R3でomitをdoc commentより前に移動した修正候補を保存した。親から新規ticket停止のため未提出。次はR3を最初に検証し、通ればMixedChartKernelを消費する。
