# FIVECORE / POLES の実余接口
固定原文: FIVECORE blob a79300605c118a7c59fa5f96a4755963879e5f8a §1、
POLES blob 0fdd4515230849ccb707e4889ffbc2f377946d9d §§1–2。
FIVECOREは a=6, selected={0,…,4}、POLESは a=7, selected={0,…,5}。

- traceDualMatrix_apply と traceDualMatrix_kills_row_frame_iff:
  原列座標のdualをTへ、同じ行画像のframe変分F*Sを消す iff T*F=0。
- original_trace_pairing: 原の選択行trace和を同一Φ・同一Tのtraceへ集約。
  quotient_basis_motion_forces_kernel は全体共通のbasis変分 S*Φ を使用。
- original_radial_cotangent_factor: 同一radialColumns Rによる
  Φのexact quotientから、元Tの R*β 因子を列ごとに得る。
- original_two_variable_singularity: δRは元実積のδx⊗y+x⊗δy。
  独立Rの左逆により Pdot=−(P δR)L を選ぶ。元チャートがこの
  線形化解を供給する必要がある。traceの消滅から両変数の2族を得る。
- original_selected_unselected_readback: T=Rβ を同じラベルで読み、
  未選択行式と選択行 T_i F_i=0 を元β式に展開。
- original_differential_cotangent_zero: 物理4式の零解のみを入口に、
  元の行チャート余接 T が零であることを結ぶ。

次の実ブロック分割：source座標 (s,ν)、target quotient (t,k) はsigma添字。
y_{sν} がsource block sの外で零なので非選択/選択行のΣνはsのみ。
Φのt成分がtarget block tの外で零なので第2変数は任意(s,t)のみ、
第1変数はs=tのみ。βの各成分を元と同じマーク・同じbasisで読む。
この物理式の形式化、全ブロック同時配置でのrank、公式GridSpanは別。
