# BAND91 第二支持ブロック W17–21・零終端（22:53再開）
固定 (13,13,91;134)、seed1/lag0、p=1009。同じ実標点、同じ対核、同じ実係数系。以前の受理36件と祖先はSHA照合のみで維持する。唯一の検証は共有dispatcher h3-dispatch-2159、STOP制御は親担当。Strict22/K17/監査22/M3350、既定メモリ床、標準3公理のみ。

## 固定再開点
連続 W0–16、別枝 W22–24/W33–35 と合わせ23/42実窓、零終端1/4。W16実型は bandCarry1818 z 34 35 band91W15Post1858 → bandCarry1818 z 37 38 band91W16Post1858、olean ef6964d6f0ccca314ddd5cfb40eef7a81a983468a0d2edd82d101f37cd5a8578。
W17で以前に受理したのはpacked C数値等式のみ（olean e2b8a137ff312d107787473414cdb69ecc500ecac7b66454f70f7334150a39bf）。その数値を実行列やcarryと同一視しない。未受理の原腕38/39・donor108・旧活動37・正規化ticketは前回のまま優先順位だけ見直し、重複生成しない。

## 後続の必要物
W17: (37,38)→(39,40)、donor108、新規38/39、幅32→自由8。
W18: (39,40)→(41,42)、donor109、新規40/41、幅30→自由6。
W19: (41,42)→(43,44)、donor110、新規42/43、幅28→自由4。
W20: (43,44)→(45,46)、donor111、新規44/45、幅26→自由2。
W21: (45,46)→(48,48)、donor112、新規46/47、幅24→Fin0。
全実carry後、W11の独立支持resetから同じzを通し、第2支持ブロック零
RectangularH3.LowDeficit.BAND.band91_second_block_zero2033 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (outside : ∀ k : Fin 91, k.val / 24 ≠ 1 → z k = 0) (k : Fin 91) (hk : k.val / 24 = 1) : z k = 0
を実際に消費する。各窓の受理前進だけでは無条件GridSpanや公式切断ではない。

## 23:14時点の実受理
W17 theorem RectangularH3.LowDeficit.BAND.band91_window17_actual_carry1858 z hz (hold : bandCarry1818 z 37 38 band91W16Post1858) : bandCarry1818 z 39 40 band91W17Post1858。source bbd2f1ee5ebfd6255c419fb8af4cb993adfa6044563ca4dbc095a00426afbdfe、olean a0254c3b0a064b91ab2b5278d9d3c498d11329c14d31dd9d74dcc10c3c559cf8。Strict2.973s/2679240KiB、監査2.380s、K5.340s/2338568KiB、guard保持10.834s・待機0.007s。
W18 theorem RectangularH3.LowDeficit.BAND.band91_window18_actual_carry1858 z hz (hold : bandCarry1818 z 39 40 band91W17Post1858) : bandCarry1818 z 41 42 band91W18Post1858。source 6226aab9f376e9ee02a7e512518473fbd53e328207e84188d86c07bcd745450f、olean a7de91ec23db704297f7d9108d49e5fc68ccf2214d58bae87afc95f02f693491。Strict2.750s/2681204KiB、監査2.376s、K5.642s/2340596KiB、保持10.893s・待機0.004s。
両者とも同じ z : Band91Coeff1858, hz : Band91CoeffSystem1858 z を消費し、元の原腕・donor・実C/正規化を物理的に照合。標準3公理のみ。

最終受理 W19: RectangularH3.LowDeficit.BAND.band91_window19_actual_carry1858 (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z) (hold : bandCarry1818 z 41 42 band91W18Post1858) : bandCarry1818 z 43 44 band91W19Post1858。source ea600d2e1665889f68a2845b005db500f7c08f8f8039a80e0a48bd65fcaf5363、olean e0d500aa870c87388440a6fe5c3e32a4a5f162c09b82f191b2d79f977deecb06、strict2.983s/2681820、audit2.539/2646696、K6.190/2342792、標準3公理。W20/21と実零終端は未受理。STOP済み。
