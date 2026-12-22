# 02:58 — 小欠損P26：右端の完全な算術・既受理Hitの照合
P26（LowerOddBoundaryCutP250225、obj804f7795…）と89祖先right-top回収、OUTER空性、BAND91実証は既受理として固定。今回も新公式cutはこの担当から0。各新規GridSpanは既祖先の物理一般定理を真に消費したもの。
1. 厳格域で `deficit_eq_floor0258`: E=floor(ab L/(L+c))。上限 `Upper+L+1=ab`、最上 c=Upper−1 で E=L。一般 E の範囲は L≤E≤floor(ab L/(L+b+1))。小欠損条件 E≤3b を別途要求。
2. `rank_window_saturation0258`: 実非空rank窓で hi=Upper−1 iff E=L、lo=b+1 iff E=E(b+1)。旧0225の空窓および厳格端点証明を再計算しない。
3. `p26_cut_list_readback0258`: p26OrderedHits0258.foldl afterHit full = scopeAfterLowerOddBoundary0225。89個の真の命題を正確順序で P26-TOP-HITS.tsv に保存。`p26_rank_top_scope_exact0258` は実右端で P26∧Cap iff 全89 Hit否定。祖先Capが全面で消えるわけではない：ここでは arithmetic top で真と証明したので不要になる。カット名だけでなく native kernelで折り畳み定義の一致を試験。
4. `matching_hit_any_deficit_multiple0258` / `grid_any_deficit_multiple0258`: Strict ∧ E=tL の全域で真の祖先Matchingと無条件GridSpan。(2t≤a≤b) は仮定にせず rank ceiling の (ct≤R) と (E=tL) から導出。小欠損では t=1,2。上端飽和(E=L)はこの実幾何で全消費可能。
5. `spare_owner_slack_iff0258`: 旧Spare Sliceの正確な算術 R mod owner と ceiling余裕の比較。未飽和右端では余裕は (R L) mod E。新しいc-ownerのSpareを仮定せず、旧第一・第二ownerだけを使用。
6. `small_deficit_four_lower_spare_hit0258` / `small_deficit_four_lower_grid0258`: a=4 の下端飽和窓全て（b上限なし）で旧Spareの中軸ownerの実証人。R=2b。新規公式cutではなく旧Hitの使用。a=5の幾何とは混同しない。
7. 未閉鎖：実P26が残す未飽和かつ全89Hitを外れるrank top。bを一律有限化していない。新証人を各rank topで供給する必要。a=5,b+1の下端族は別の実Geometry候補であり、算術だけでGridSpanを主張しない。
8. root側で別途pairedした正確なP26消費 `P26NoDivisibleDeficit0258`（obj f357a012…）は第22祖先Matchingへ戻る。これにより、P26小欠損right-topの上端飽和 E=L と他のE=tLは候補から除外済み。新cutを追加したのではない。
以上の確定算術から、実P26小欠損では E=L,2L は除外、L<E≤3b<3L。したがって E は L+1…2L−1 又は 2L+1…3b（後者は空の場合あり）。これは固定a,bの厳密なE範囲の必要条件であり、区間内すべてが存在する主張ではない：lo≤hiと89個の否定を必ず保持。
9. paired `matching_gate_minimal_owners0258`：Strictのみの下、旧直接Matching Gateは (clceil E/Lceil≤R) と正確に同値。owner数2t≤a,bはこの不等式と最小tから自動的に出る。 `grid_of_minimal_owners0258` はこの条件を真に物理Matchingへ消費（obj d8982d64…）。任意のE倍数より広く、既祖先に含まれるため新cutは不要。
10. paired `small_deficit_at_first_c_iff0258`：4≤a≤b で最左 c=b+1 の E≤3b と a≤5 は同値（obj e0ad474c…）。paired `five_lower_clamp_singleton0258`：a=5 の下端飽和plateauは c=b+1 だけ（obj f733886d…）。下端a=4の既Spare実幾何は受理済み。native P26の最後の消費は別途確認。
既受理BAND91では a=b=13、L=24、R=134、E=35、floor(134·24/35)=91 で今回のright-topそのもの。BANDの物理証明は再計算していない。BAND95（R=135, E=34, hi=95）は別の旧固定Hit (92≤c≤95) と一致し、その復元検証をBAND91の公式除外と混同しない。
