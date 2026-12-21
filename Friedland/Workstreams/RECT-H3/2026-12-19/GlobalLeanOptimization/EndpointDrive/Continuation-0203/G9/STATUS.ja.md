# 02:03 → 02:28 / 一般G9

## 二相受理（詳細は acceptance.tsv）

- `g8_guarded_ledger_charge2342`：物理occupied ledgerから同じ原左・右spanの順位と成長を読み、正確なraw chargeを供給。
- `g8_dp_local_of_guarded_charge0027` と `g8_dp_le_literal_readback0027`：元の順位条件とchargeから、既受理DPの状態を直接供給。
- `g8_original_prefix_to_same_fibre0027` と `g8_same_fibre_dp_lower0113`：元ラベルの順序を保存して各fibreの同じ費用和でDP下界を得る。
- `g8_guarded_actual_book0134`：任意の実occupied pivot-guarded chartに hBook を実際に供給。
- `g8_actual_ordinary_projector_of_dp_margin0134`：hBookを直接消費。正確な未供給算術は `r*(card I+card J-r)-1 < ∑ b, g8RankDP0027 (g8ActualFibreSelections0134 part sel b) r`。受理は原raw座標の非零例外多項式であって、全射そのものではない。
- `g9_literal_singleton_budget0203` と `g9_singleton_exact_rect_loss0203`：singleton実quotientの N+D=AB および A≥2t, A≤B, 2≤r≤2t−2 の exact half-rank loss +1 を厳密に比較。`g9_singleton_nonflat_occupied_budget0203` はこの算術を既受理比較に実消費し、hOrd、hSpecial、hJoinを残す。

## 未完了と除外

普通ドナー配分の実際の全rank strict margin、正規化共有橋の同一rawチャートへの一回のjoin、元接列と重みcross列が同じ `x y base extra order picks` において対消滅したときの実 `hzero` は未完。rank2 の特別群は3を下界とし4としない。無条件GridSpan、新規公式除外、Git pushはなし。source-only候補を受理済みと混同しない。

## 締切直前の追加受理

- `g8_actual_one_star_rank_two0203` と `g8_actual_one_star_flat0203`：実先行通常数nと後続次数dを保持。rank 2 は n+min(4+d,1+2d)、r≥3かつd+1≤rは n+1+3d。3.270秒/独立3.222秒。
- `g2_actual_triple_original_charts0203`：同じ非根基 yβ に対する元 xβ,v,xk の3本の消滅を、実 M·yβ の単一非零座標から原行列のrank 3として供給し、元の先行raw座標を保持する有限有理chartに接続。第4の xk・yk 条件、根基枝、普通群とのjoin、同じ物理接行列のhzeroは依然別。3.268秒/独立は対応するreceiptを参照。
