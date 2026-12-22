# 元チャートで残る正確な入力

hInv の幾何・レコード側は x2_cotype_native_hInv1444。
入力 ht は、同じ t における次の4項：
1. 元 basic slope と、元非basic star の差がすべて非零。
2. 全 owner の同じ Source frame の det 非零。
3. 元 NativePivotGuard0203（同じ受信先 g、隣接 p、SY/SZ）。
4. 元 NativeKernelCondition0203（Pnext は同じ ambient restriction t∘Sum.inl から作る）。
出力 t' は同じ Ω ⊕ Σg CotypeOwnerSlot1444、t'∘Sum.inl=t∘Sum.inl、同じ guard、
同じ e と実 target banks から読む元 NativeCoord の逆置換。
この定理は guard の非空存在、genericity、物理 H0/Hall の存在を含まない。

型として残る hG（principal-open）：
  ∃ q : MvPolynomial Raw K, q ≠ 0 ∧
    ∀ t : Raw → K, eval t q ≠ 0 →
      cotypeNativeGuard1444 star e Next Out Own g p SY SZ Pnext t
次元核成員は単なる「存在するから開」とせず、同じ cotype 評価点での
U_i, U_next の交差次元、S の指定列独立、J の単射、および target 列の
U_next への包含から x2_cotype_forced_native_kernel1444 で直接供給する。
非零源 det と slope、top pivot は同じ元 ring に引き戻した有限積にまとめる。
Hall の chosen minor は固定 Guard に入れず、別々の witness は同じ
origin に実入場したことを示してから積をとる。

実入場に必要な「同じ」データ：元 (77) と (78) の P_g は元 U_g の実標準商、
各 owner 外部バンクの厳密な交差、元 W/W′/WC、原速度と第三因子、元ラベル。
source 補完は N=J⁻¹(Uout) の中と、全 source の外側に分け、全 Out 列を
その真の Out bank の係数へ戻す。式(78) の H0 および Hall の同時非零が
Field hInv だけから従うわけではない。
最後に、同じ元体の点で真の M,d,L と η→θ→δ を読み、既受理の最終行列への
 consumer を満たす必要が残る。無条件 GridSpan・公式除外には未到達。
