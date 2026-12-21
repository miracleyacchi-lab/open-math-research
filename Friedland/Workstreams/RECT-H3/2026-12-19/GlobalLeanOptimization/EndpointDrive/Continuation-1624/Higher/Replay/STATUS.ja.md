## HIGHER 静的無割引枝（16:24再開）

凍結1552/1600から、既存の保持記録ガードと固定Pの実コアを
同一のアフィン行列 P_i = root_i + L A_i + R B_i として接続した。

- `Verified/HigherActualSamePPolynomial1624.lean`
  `RectangularH3.LowDeficit.higher_actual_same_p_polynomial_eval1624`
  は、同じ二所有者行列 L,R に対するアフィン行列の成分読戻し。
  `RectangularH3.LowDeficit.higher_actual_anchored_original_test1624`
  は、その原コアの可逆チャート上で保持記録と同じ像を持つ
  anchor c₀ があれば、1600の固定可逆ゲージを具体的アフィン
  行列に適用し、元anchorと全辺の simple characteristic polynomial
  を保った非零スカラー fibre F を返す。F の全評価が、選んだ
  同一水平行列における Q の評価と一致する。
  Strict 3.428秒/2,515,996 KiB、独立 4.040秒/2,184,800 KiB。
  監査: propext, Classical.choice, Quot.sound。

未供給の幾何は、選択保持記録の固定Pから作る実三所有者の
係数を全ラベルの具体的anchor表 c₀ に戻すこと、および
元の対行列の微分像における遺却しない正規空間の完全生成
(`higher_retained_normal_same_raw_reference1139` の hN:
 `LinearMap.range (N i).mulVecLin = LinearMap.ker (higherRetainedRows
 (higherRetainedFromRaw ex ey Φ) i).mulVecLin`)。
真の Schubert guard を原 raw に移すには、同じ純積ロスターの
radialSpan=ker Φ、同一保持標点の hx/hy、実行列での可逆pivot、
その原chartのrank上界が要る。原chartの hN を
別の非零記録から与えたことにはならない。従って今回まだ
unconditional Formula4/GridSpan/公式cut はない。

再生は凍結1600までの先行 .olean を既定の同じバージョンで
復元し、Replay/replay.sh を h3-higher-1624/ に Verified ソースと
置き、`bash h3-higher-1624/replay.sh HigherActualSamePPolynomial1624 R4`。
研究用再現手順であり既受理分の再走を指示しない。

残存入力の切り分け：
1. `higher_fixed_p_from_selected_record1422` の F_i を、同じ
   `higher_actual_private_split1422` の座標へ写す。
   各差 F_i−root_i の D 成分が0であることから
   `higher_actual_same_p_block_readback1248` の A_i,B_i を
   得る。一つの頂点表の anchor に0、実 append 辺のラベルに
   A_i,B_i を入れる（同じ辺ラベルに別値を入れない）。
   これが `higher_actual_anchored_original_test1624` の
   `hAnchorInj` と `hAnchorRange` を供給する。
2. 選んだ c の単純辺を `higher_actual_owner_iteration1312` が
   消費する。別の c を選んでスカラー枠を満たすのは不可。
   元 S×隣接 h-slot と列幅で Bscalar を発行し、
   `higherT0PhysicalSlotLead` の全射性は同じ原三所有者の
   全射性から `higher_t0_slot_lead_exact` とブロック和で供給。
3. 全水平行を join した原スカラー C を使って得た保持記録に
   `higher_retained_schubert_reach1139` を直接適用できるよう、
   実Φでの各水平セル（可逆ゲージ後）、垂直セル、crossセルの
   係数一致を証明する。固定可逆ゲージは水平像だけを取り替え、
   スカラーとcrossの像を変えない。
   得られる `range N = ker retainedRows` からの N の単射性は
   `E=L+f` と行数 L、階数上界 ≤L から核次元 ≥f、次元が f
   以下の range N と同一であることを使える。
4. その同じ Φ を用いた raw 正規枠を
   `higher_retained_normal_same_raw_reference1139` に渡し、
   `actual_schubert_guard_of_physical_raw_reference` の元 raw
   pivot/rank chartで非消滅させる。凍結 native Formula4 の
   実最大点・実radicalと比較し、無割引 sqrt 枝でのみ静的
   算術矛盾を消費する。

同じ平方根 t=0 の実スカラー証人を供給する新規K：
- `RectangularH3.LowDeficit.higher_actual_scalar_slot_index1624`
  （`Verified/HigherActualScalarSlotIndex1624.lean`）は
  canonical scalar basis を元の文字通りの予備行上の
  `Σ σ,Fin(m σ)` に再添字付けし、元の3幅の埋込みを供給。
  各非印ラベルは同じ予備行と同じ元座標を読み、各印ラベルの
  対角は変えない。Strict 3.233秒/3,359,012 KiB、
  独立4.690秒/2,952,084 KiB、標準3公理。
- `RectangularH3.LowDeficit.higher_actual_scalar_fibre_hit1624`
  （`Verified/HigherActualScalarFibreHit1624.lean`）はその
  対角を保つ実 Bscalar と同じ元 h-slot/F/offset を使い、
  具体非零スカラー fibre に希望される実予備行の独立スロット
  と C 荷重を `higher_t0_obstruction_hit` の実消費で供給。
  標点とはまだ接続していない。Strict 3.208秒/2,435,648 KiB、
  独立4.348秒/2,108,356 KiB、標準3公理。

幅の実三所有者供給の最短式：
`v : Fin 3 × Fin B → ℂ` の3スライスを
`vᵢ j := v (i,j)` とすると
`higherT0PhysicalSlotLead actual own *ᵥ v = ∑ i, actual (own i) vᵢ`。
`Fintype.sum_prod_type` と凍結 `higher_t0_slot_lead_exact`
を使う。rootの導入前からある3行を unchanged として保持し、
添字は `h+(h−1)(k−h)=2k−3` の原ベース行。
静的 sqrt 枝では h=3。3自由スロットを一般 h や可動Zへ
拡大する必要はない。枠負荷の挿入後も同じ A_i, B_i を
元の二辺の差として用い、異なる選点は使わない。

原 raw への具体的な係数照合：
`higherJoinedTensor1552` を通した同じ `Φ = G ⊕ C` で、
水平セルには `G (thirdPureRow (Pi.single mark 1) (Pi.single j 1))`、
縦および交差セルには `C a (Pi.single j 1)` が入る。
非零スカラー fibre は後者を変えずに供給する。前者には
`g_i (Pi.single j 1)` を挿入した係数関数で test を評価するが、
g_i は可逆なので i ごとの全水平セル像の span は不変。
従って全 retained rows の span と核が同一であることを
raw readback前に比較する。個別 scalar 座標の一致と
全水平 span の一致を混同しない。

更新：`RectangularH3.LowDeficit.higher_actual_physical_anchor1624`
（`Verified/HigherActualPhysicalAnchor1624.lean`）もK合格。
元私有分解 e、実行写像 selected/root の同じD射影、保持行の
文字通りの一致から、anchor表 c₀ 自体を構成する。各変更行の
二つの私有差を別の辺に置き、保持行はゼロanchorを読む。
`higher_actual_anchored_original_test1624` を直接消費して
同じ c、全単純辺、同一 gauge、具体非零スカラー fibre を返す。
Strict 3.765秒/2,526,696 KiB、独立4.269秒/2,184,996 KiB、
標準3公理。hAnchor の座標表は未供給でなくなったが、この
宣言に元保持記録の実 e、selected/root、D一致を実際に渡す
トップレベル適用はまだ。最初の左右所有者は変更行でなく、
固定P供給を適用するのは左右二者を除いた添字族のみとする。
その後同じ配置上で scalar fibre の実ヒット、純積 radial 核、
水平span/交差/垂直一致、raw GS 適用が必要。
