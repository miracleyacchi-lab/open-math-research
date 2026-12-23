# 担当E 1225 V24 a4の継続
基準P50 scopeAfterFiveM181140。第4版・統合稿V24・旧受理固定。親のみGit。単一dispatcher、-j1 -M3350、strict/audit22s・K17s、5M18およびa4c15切断固定。
V24原PDF、原tex実読解。PDF SHA 62cc2b8926c81905e6f73a6e9d20e2b5d079504a39cccad86a96ef0c82669cad、Source.zip SHA5ec0549b371e496b3f69171b69ebed100e652fa76ae17002d4a47abf81dc62f9。V24-CORRESPONDENCE.tsv はA4-01～10、§6.7–6.24の紙面証明と正確なLean消費・不足を区別。旧even長60欠落・全a4 148欠落を一括復元しない。旧FourP42Residual-r1は3432700KiB interpreter OOMで未受理、個別FourP42FirstExcess1015とFourP40Bounds1015は受理済、この差を明示。
## 実受理
Period/GaleVariablePeriod1225.lean:
RectangularH3.Gale.grid_of_gale_variable_period1225 {a b c r q : ℕ}
    (w k : Fin q→ℕ) (hw : ∑ t,w t=r) (hk : (∑ t,k t)+c=r)
    (e : ∀ t,Fin (w t)↪Fin r)
    (G : ∀ t,Fin (k t)→Fin (w t)→ℂ)
    (hG : ∀ t,∃ x : Fin r→Fin a→ℂ,∃ y : Fin r→Fin b→ℂ,
      GaleDirect (e t) (G t) x y) : GridSpan a b c r
strict/audit/K受理、標準3公理。object53a7b7247c15c741ce504f70fdf8e9ca4c3891a6d4a64063a26df8c6d14116ba。旧uniformと異なり任意行数のperiodを同一原raw有限非零積で選び、正確な総Γ行数に接続。幾何witness供給が別仮定。a4全称GridSpan/公式cutとはしない。
## c17の短い実出口
旧cross_four_one_row1140受理済を直接消費。R=(Fin2×Fin7)⊕Fin8、物理B=Fin3×Fin3。Base9とExtra4の実masked witness、2行と1行をそれぞれ得て、variable periodでBase9を2回、Extra4を1回選び、総印22・総行5、5+17=22に接続。旧9/13分割の同一期間内も分離できる。個別新探索なし。Geometry-r3のsource全鎖：crossEight→nativeEight witness→schedule→sharedRaw→blockGale→fullGale→Grid。crossEight r0/r1/r2の失敗はFincastLE、関数零、norm_numの符号変形読戻しのみ、r3修正投入。残 c17 P50実所属はScope/FourB9C17P50Actual1225.leanで旧P49受理から5×36×41 singleton否定、未受理。
## 一般V24実仮定
- PaperArith/FourV24Budget1225,FourV24OddBudget1225 は旧受理の歴史ソースから必要な数式（§6.16,17）だけの小型再構成。P50 long前提は直接FourP50Long1225（c≤b+2ならR=2bのSpare hit、祖先否定を消費）を投入。全称一般の数学的6.14出口は未供給。
- PaperPencil/FourV24PowerPair1225 は§6.11の実k+2 Vandermonde評価からdual係数関係、FourV24PencilBase1225 は実native power/extra行のkernel・det=1 pivot、FourV24PencilCorrection1225 は任意Pの同じ固定pivot Cramer correction、実kernelとbase scale、ringhom map。全て未受理。これらから同一P上の非空開積・独立性・任意通常/差商検査へ接続するのが次段。
- PaperJet/FourV24DifferenceJet1225 は§6.12の元接行列差商恒等式、λ一次係数を座標式として実証明中。全射への接続は別仮定。未受理。
- 一様Gale不足は1059受理で固定。一般variable period出口が受理されても整数割当と局所Gale存在は未証明。旧148閉包の全復元や未検証数学の公理化なし。

### 12:42時点追加受理
- Geometry-r3/FourBlockCrossEight1225.lean RectangularH3.Four.Multirow.cross_eight_two_rows1225：2×4の外部ラベル、各radial・foreign arms零、追加nativeの F(p)(0)(3)+F(p)(1)(3)=0 とΓ2行消滅から全F=0。strict 3.439s/2380516 KiB、audit 2.294s/2322156、K 4.659s/2039380、object e9c2f3aa10e53f0f4b6bd43abaab2ef3615dd6bc13dcee35a658277cf8db5ff1。旧cross4の二行共有を明示。
- Native-r1/FourNativeEight1225.lean: foreign_with_extra_masked_witness1225, foreign_eight_masked_witness1225, foreign_four_masked_witness1225。7-native+新第8ラベル x=e3,y=e0+e1 を同じ元masked配置で実現。strict 2.234s/2356092、audit 2.022s/2323024、K 4.822s/2037756、object f571c7b410fef78bf0733c528ce4392544499640d2e1f2c39afd5e3ea01b3dd4、ソース 1aaf277a2334c28479a02eef90c83db9c953d0828562d78261b8b8f3092adbdd。標準3公理のみ。c17元raw共通化、Gale全射、GridSpanは未。
- V24 §6.52の正余り条件はa=4で満たせないので、既受理のuniform period障害を消せない。これを理由にa4不成立とはしない。一般の本来の§6.14/6.15証明に必要な評価多項式、Pencilの実行列、差商を小型化する経路を継続。c17は専用のnonuniform periodで幾何入力を閉鎖する。
12:42親から、追加P50所属検証は今回要らない方針（P49 live既受理、P50の追加5×36×41 singletonは別座標）により未起動退避された。c17はa4全称の最終部品としてGridSpan/Validのみ。公式cutは増やさない。Schedule-r1 の残り有限native17の単射はFin.lastCasesの型変換エラーのみで、Schedule-r2の独立なnativeFun17総有限命題への決定証明へ切替。旧受理は再走なし。
12:44 Schedule-r3/FourB9C17Schedule1225 は厳格・監査・K受理。R=22ラベル、7+7+8 owner、base9・extra4の有限被覆とγ五点/八点の文字通り係数照合、各foreign条件を同一元割当で供給。object 0556e7652e34fb2106b365edde35fb88ecfda55aa745464427bbbc60c587f169。strict 3.092s/2417500 KiB K4.721s/2044352KiB、標準公理のみ。旧Schedule-r1/r2は型失敗、r3で確定した有限証人。次のSharedRawを実依存に接続。
12:45 共通rawと局所全射の接続まで受理。Geometry-r4/FourB9C17SharedRaw1225.lean local_common_raw17 : ∃ z : RawF17→ℂ, ∀ t, tests17 t (rawX17 z) (fun p j=>rawY17 z p (t,j))、object 4d776246c1eb06f0dffa929bd9e8574a34f119f2a8c568b732b42d3f2f1c91b5。Geometry-r5/FourB9C17BlockGale1225.lean の増分は native/foreign 被覆と係数一致から base/extra 局所全射を導く実消費（r4はunused linterのみ）。Geometry-r5/FourB9C17FullGale1225.lean full_base_extra_gale17 : ∃ x : RR17→Fin 4→ℂ, ∃ y : RR17→BB17→ℂ, GaleDirect base17 gammaBase17 x y ∧ GaleDirect extra17 (fun (_ : Fin 1) (_ : VV17)=>1) x y を厳格・独立受理。Grid-r5はGaleUniformPeriod2258の旧LP未供給のみで失敗、既受理Periodの実LPと閉包の不足を補ったr6投入。

## 最終成果 12:47
**新規無条件固定形式** Geometry-r10/FourB9C17Grid1225.lean
RectangularH3.Four.Multirow.grid_four_b9_c17_multirow1225 : GridSpan 4 9 17 22
- strict2.819s 2597900KiB、audit2.695s 2572112KiB、K6.450s 2271132KiB、propext/Classical.choice/Quot.soundのみ。
- source SHA256 296604cf6c2d0b3ac7354c73ae036b99343ccdf362c3d33d7805ea446ae49865、olean ccfdea7acf6be9c4472189ba29a39003fbe3af831afd8102aa4cded0a93c5195。
Geometry-r10/FourB9C17Valid1225.lean:
RectangularH3.Backwards107.fourB9C17MultirowHit1225 : Scope := fun a b c=>a=4 ∧ b=9 ∧ c=17
RectangularH3.Backwards107.valid_four_b9_c17_multirow1225 : Valid fourB9C17MultirowHit1225
- strict2.664s 2801540KiB、audit2.578s 2776288KiB、K6.176s 2466832KiB、標準3公理。
- source 99da1e3a5b8ffb7c39cd9aeff948521280d0c71d0ecc3409584adf9fbd7b62fb、olean 79dfd53dd8ef62e038f5f674bf5b50a2ddc24288d6ce6da3fd04e0ee1896dd15。
二種類の実Gale witnessを、同一の元R=22 pair変数に選ぶ。9幅2行を2周期、4幅1行を1周期に搬送した上、共通rawに有限積で選び、w総22、k総5、c=17を供給。c17は既受理c15と異なる構成。最終のdependent Finケース・relabel型差は具体的な change で閉じた。旧Grid-r5のLP不足、r6〜r9の型差は数学的反証ではなく型失敗。
公式根への追加cutはユーザー方針に従い行わない。現行全称a4の重要な固定部品として保存。c17以外のa4長枝（偶数・均衡奇数・不均衡奇数）は未証明、旧一様Gale障害は保持。V24 §6.8–6.24の未供給：固定P商のrank1核独立性・同一非零小行列、差商→真正接線、matrix polynomial区間係数、paired odd δ構成。紙面一般補題候補は本時点未起動なら未検証。P50全称出口は未証明であり、H3全域は未完成。
12:47未起動7一般候補（FourV24Budget/OddBudget/PowerPair/PencilBase/PencilCorrection/DifferenceJet/FourP50Long）は親方針・残時間によりwithdrawn、Lean結果なし。次回の一般a4ではまずPaperArithの仮定供給と§6.11の商基底を消費し、数値例の新探索やc17再計算をしない。本時点以後新ticketなし。REPLAY-1225.json（9受理の正確なticket LP・receipt・result）、ACCEPTED-SHA256SUMS、TICKETS-1225.tsvを保存。
