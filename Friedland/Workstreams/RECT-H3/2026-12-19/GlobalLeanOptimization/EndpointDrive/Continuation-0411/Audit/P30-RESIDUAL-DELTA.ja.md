# rank-topの実出口と13葉の再接続（今回）
P29の実92cut閉包から、P30=afterHit P29 activeGroupedHit0411を正規消費した。同じ元Scope、祖先Cap、座標順を保持する。P30でのrank-top主経路:
```lean
RectangularH3.Backwards107.official_p30_iff_all_rank_tops0411 :
  H3Exact ↔ P30AllRankTopInputs0411
P30AllRankTopInputs0411 := OrderedRankTopInputs0338 p30OrderedHits0411
p30OrderedHits0411 := p29OrderedHits0338 ++ [activeGroupedHit0411]
```
全域の入力は ∀ a b r : ℕ, 4≤a → a≤b → 0<r → r<a*b → smallRankLow0225 a b r≤smallRankHigh0225 a b r → (∀ hit ∈ p30OrderedHits0411, ¬hit a b (smallRankHigh0225 a b r)) → GridSpan a b (smallRankHigh0225 a b r) r。
P30 93祖先とfoldl afterHit fullの正確な読戻しを受理。真の右端に限ってCap自動。一般の点の祖先Capを除去していない。
```lean
RectangularH3.Backwards107.ordered_rank_tops_iff_rank_top_leaves0411
 (hits : List Scope) :
 OrderedRankTopInputs0338 hits ↔ OrderedRankTopLeafInputs0411 hits
RectangularH3.Backwards107.official_p29_iff_rank_top_leaves0411 :
 H3Exact ↔ OrderedRankTopLeafInputs0411 p29OrderedHits0338
RectangularH3.Backwards107.official_p30_iff_rank_top_leaves0411 :
 H3Exact ↔ OrderedRankTopLeafInputs0411 p30OrderedHits0411
```
この同値は13葉の証明を完成させたものではなく、必要な全配置の残存義務を正確に集約する。葉条件は既受理ReducedLeafInputs0013をそのまま消費。旧rank-top全域の証明を再実行しない。
|葉|供給済み／次の必須入力|
|---|---|
|early|実分割配送一般gate、同幅集約、既受理元物理コンパイラ。両奇t4の範囲追加。c=L両奇下側、c<L、他t4が残る。|
|smallDeficit|a5 odd/even rank、Matching/Spare補集合、共通支持starの合成、奇／偶具体seed出口。高密度への配送の無根拠適用なし。|
|firstAxes|7≤a≤12。P30任意分割の成立範囲は新除外候補、他の高さ/幅の実予算不足。|
|largeFirst|既受理HIGHER/Case3aの条件外、分割gateで実条件成立部分を除去。|
|smallWide|G9偶奇混合広幅の予算外・t<6・G8/G2。|
|smallLower|付録Sの実整数割当と共通配置。|
|smallUpper34|同一支持原実幾何。|
|smallUpper35|同一支持原実幾何、幅違いを維持。|
|outer|既受理高欠損・配送の条件外。|
|braid|satellite parking/実配置、条件外。|
|projective|4a≤b<400a、共通コア商の具体入力。|
|centered|marked-j実H0、同時Generic guard、全Hall・h0/hReadと最終Rado消費。|
|upper47|実117鍵等の真残存条件と階数証人。|
全域の閉鎖済み葉は0（rank-top全域供給なし）。外部検索した点数は実残存数ではない。

## 追加: P31への正規実消費（最新）
```lean
RectangularH3.Backwards107.official_after_odd_five_bottom_0411 :
 H3Exact ↔ Ends scopeAfterOddFiveBottom0411
RectangularH3.Backwards107.official_p31_iff_all_rank_tops0411 :
 H3Exact ↔ P31AllRankTopInputs0411
RectangularH3.Backwards107.official_p31_iff_rank_top_leaves0411 :
 H3Exact ↔ OrderedRankTopLeafInputs0411 p31OrderedHits0411
```
p31OrderedHits0411 = p30OrderedHits0411 ++ [fiveBottomOddHit0411] (94)。rank_top_guard true hi, foldl afterHit full = P31。奇数底辺 (a,b,c)=(5,2m+1,2m+2), m≥5 を全域cut。真P30残存例 (5,11,12;26)。Group P30 true (7,55,64;199); 27≤m≤45同一合法grouped shape（33..45は一つのアフィン構成）を検証、13別配置の数値証明書は撤回。同じGate consumer。全域13葉は未閉鎖、各葉の未供給型は上述。BANDはP31 live、groupedMarginの総和が rL−cE であること、正確に31という slack から M≤11 とその矛盾を使い、古い単一置換必要条件を不正に流用していない。

### a=7, b odd, c=b+9 の全幅
RectangularH3.Backwards107.no_odd_seven_t4_p30_0411 {m : ℕ} (hm : 3≤m) : ¬ scopeAfterGroupedShift0411 7 (2*m+1) (2*m+10) と no_odd_seven_t4_shape_p30_0411 {b c : ℕ} (hs : Strict 7 b c) (hb : b%2=1) (hc : c=b+9) : ¬scopeAfterGroupedShift0411 7 b c を実受理。object59bba6185fddb26be18cb02444b1fac31550eed797cfd834688ab7c769cfee49。3..12 grouped, 13..26 active, 27..45 grouped, ≥46既受理P22 ancestorを実消費。これは全13葉のうち一部分の完全閉鎖であり、全early/firstAxes葉の閉鎖ではない。P31はafterHitでP30の部分集合なので再導入されない。
P31の直接消費もpaired（EmptyA7OddT4P310411, obj 5e71be4079d3cd9b6d80deb3bae235d8bce4a6569b5d4ece83c46f264127c6b9）。第三・第四等の一般他軸領域は未解決。
