# 長方形H3 23:33継続
基準 bf0fb19efba1b32f6418c54562631aea16292905、P19。435ファイルの保存マニフェストSHA一致、P19 root 7f6209fb3dc2af99022d6c8e80d22aebde45f8e63786a3599bf651c143181025。Lean4.33.1、固定Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22s、K17s、単一guard・床4450000KiB、許容3公理を維持。旧原本再走なし。研究ブランチ research/rect-h3-global-lean-plan-20261219 のみ、公式提出・PRなし。

## 最優先BAND91: 第2区画零終端
W20・W21 actual、区画2の真の零性を同じ Band91CoeffSystem1858 上で連鎖し、既受理band_terminal_onesided1818へ供給。
RectangularH3.LowDeficit.BAND.band91_second_block_zero2033
(z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
(outside : ∀ k : Fin 91, k.val / 24 ≠ 1 → z k = 0)
(k : Fin 91) (hk : k.val / 24 = 1) : z k = 0。
source31b1fd59d9c5aceca65e13d172471190d24d31e35948a3d7e223c608c74fb23a、object e0d7cd2639eb18eb758488df17e3a0ca3dc196e0e0329cd9747da61eceb49c54。
Strict2.855s/2669012KiB、audit2.786s/2640124、K6.156s/2336712KiB。標準3公理。外部数値ではなく(48,48,Fin0)の真の実搬送。第2終端追加で2/4。
W26も同じ実carry受理 object27622c2e5cc14f596f8588f63d1c85485a32e1c6eeb8b8eca6b7024662e98c6c。区画2の担当を区画3へexclusive handoff、区画4は別担当。重複投入なし。暫定32/42実carry。固定commit 7b9030db3a2ae6625822a074de67017b106a46b0 に区画2終端を含む逐次封印を保存。

## P20 / P21（新規公式cut 2）
P20: RectangularH3.Backwards107.official_after_below_three15_2333 : H3Exact ↔ Ends scopeAfterBelowThree15_2333。m=8..10, a=15,b=2m,c=2m+14 の3形式。P19実生存 (15,18,32;138) を確認しcut。幾何は既受理active型のgrouped実標点、6幅1 donorから3受信先への合法配送。P20空選択再生 6834/11715, object ba51f064d1bdad5a4b4265c21082a125537c6d32baba27fc39ead846f1599f37。strict4.313s/3445004KiB, audit2.696s/3403088KiB, K2.923s/3085080KiB。
P21: RectangularH3.Backwards107.official_after_odd_t2_residual_6713_2253 : H3Exact ↔ Ends scopeAfterOddT2Residual67132253。P20上の(6,7,13;23) singleton。実GridSpanは旧6ドナー同一原ロスター。空選択再生 6838/11715, object 7dba9390b8ab686152cbc9b9f8b4625dbd073ca15e1fcc1159fba272c2b60932。strict3.070/3443964KiB, audit2.244/3403364KiB, K2.962/3086372KiB。2根とも原閉包SHA一致・標準3公理。P20親はP19、P21親はP20。P21遠隔保存 aa2769e333f3aec110d45cef51c02c1641f916c1。
OUTER: RectangularH3.outer_short_exact_rank2333 {a b t : Nat} (ha:25≤a)(ha':a≤47)(hb:400*a≤b)(ht:1≤t)(ht':t≤4) : expected a b (a+b-2+t)=(a*(2*b+t)+3)/4。strict3.145s/2593744KiB, audit2.065s/2548128, K2.867s/2249504、3公理。旧Scopeと合成した範囲全域の空性はメモリ停止、未受理。分離した旧P16への小型消費を準備。a7 odd t4 geometryは受理、P19実生存はメモリ停止。まだcutしない。

P20/P21のRESULT・PARENTおよびNEW-OFFICIAL-ROOTを固定SHAから遠隔読戻ししGit blob SHAすべて一致。親閉包を更新前と一致確認済み。

## 中央 X.2
R3 x2_starless_projection2253 は型エラーを修正しstrict5.168s/2303624KiB、audit4.619s/2268284KiB、標準3公理。しかし独立K17.044s/722672KiB exit124のため未受理。不要なX2SecondaryStripePhysical0412を除いた実核への直接importを準備。StarKillの元strict/audit成功・K時間停止とthin版は別記録。元(77)の同一オーナー、同じW/WP/WC・傾き・速度・z・anchor、h_z/h_y/h_kill/h_Lead/hOwner、混在全ownerのH0、全Hallのh_0/hD/hDiag/hOff/hLocal/hRead、同一M,d,Lのh0/hRead、長枝(P>ℓ*)と例外を供給する必要が残る。全実GenericやGridSpanは未証明、公式cutなし。
## 候補・失敗の区別
a7奇数t4は RectangularH3.EarlyTransport46.grid_odd_seven_t4_2253 {m : ℕ} (hm : 46≤m) : GridSpan 7 (2*m+1) (2*m+10) (7*m+11) がpaired。object7552864085e0273350afad45cd644bf726472e4d697918471ba1b7551c664b6f。原P19 Scope/Capはメモリ停止344万KiB級で未確定。P4祖先と後続cutに分けた正規証明を準備。5,5,7はP19生存未受理（strict4.812s/3437536KiB exit134、K未実施）、新規数値生成なし。OUTERはrank公式のみ受理。小型Scope証明の資源失敗は数学的反例ではない。P37/P38旧復元・既受理旧点再検証・a9同一純cyclic・巨大中央列挙・公式提出は実施しない。

W38, W39, W40 実carry受理。W40(87,88)→(89,90) object40da962cd0835bd539c6180d90ee2277117cc11bd12a36c870597f4a30060068、strict5.064s/2681172KiB、audit4.517s/2644324KiB、K15.258s/2340360KiB。物理同一zと原sys、標準3公理。旧受理幅K上限を維持し、未受理幅≥32は分離。ここまで35/42、終端2/4。W41のみ第4区画に残る。
W41物理17列は最初のstrictで未使用binder警告（warningAsError）によりexit1、修正は `_a` だけで同じデータ。r2の実Cは厳格・独立受理（K14.744s/2401564 KiB）。実carryおよび零終端は別受理を要求する。W27 packed norm・旧実積・arm59物理は部分受理であり窓完了ではない。
W41の同一実carry `RectangularH3.LowDeficit.BAND.band91_window41_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 89 90 band91W40Post1858) : bandCarry1818 z 91 91 band91W41Post1858` 合格。object5a04a546bb53706413006594bbceee00ae5573d9e9dcac0c83060150c355d36a、strict4.881s/2682784KiB、audit4.559s/2646116、K15.753s/2341912、許容3公理。実carry36/42 (W0–26,W33–41)、W27–32の6窓が残る。
## 最終確定（2026-12-23 00:00 JST直前）
Block4零終端が実carry W33–41から合格。RectangularH3.LowDeficit.BAND.band91_block4_zero_2159 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (outside : ∀ k : Fin 91, k.val / 24 ≠ 3 → z k = 0) (k : Fin 91) (_hk : k.val / 24 = 3) : z k = 0。strict3.332s/2674764KiB、audit3.367s/2646104、K11.227s/2342072、標準3公理。最終実carry36/42、終端3/4。第3区画 W27–32と零終端だけが残る。W27のpacked norm、実old reader積、arm59実物理とnative kernelまで部分受理、次は他のarm60/61とdonor118、実carry。原全四区画からの GridSpan 13 13 91 134 は未受理。P21生存輸送ソースも未起動。
最新公式根P21、公式切断2。局所無条件のa7枝は未統合。中央ThinおよびOUTER分離proofは未起動、条件付き・strictのみを無条件受理としない。13葉全域閉鎖0、公式H3Exact全域は未完成。
2aa6cc94de63c378693344fa74a3d5e55cf5adde9a7b302400473d2e506af8d4  h3-link-2159/Windows/Band91Block4Exit2159.lean
1108bdb339d238387f1b43f361bd276e2b85242b2a303dfc0df5222a6328983f  h3-link-2159/Windows/Band91Block4Exit2159.olean
50ae8beef094a5ea623f768690706d6fbeba6b2225fd764abf8fb796c6aa7bd8  h3-link-2159/Windows/Band91Block4Exit2159.strict.log
ba06da8208e2f99f582ae248e35ca97ca78a47241d35f4752c6aca2a8f975cd3  h3-link-2159/Windows/Band91Block4Exit2159.kernel.log
