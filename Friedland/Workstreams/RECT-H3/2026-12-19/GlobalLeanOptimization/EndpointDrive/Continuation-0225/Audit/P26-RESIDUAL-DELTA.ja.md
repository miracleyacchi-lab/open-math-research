# 02:25・P26の正準13葉差分
実根 `RectangularH3.Backwards107.official_after_lower_odd_boundary0225 : H3Exact ↔ Ends scopeAfterLowerOddBoundary0225`、同SHA 804f779506875380f54b10317f841cf218face5c20ba731c3d734fc5f13faa1d のfresh replay。旧P25の88切断に lowerOddBoundaryHit0225 を加えた89個の真の Valid のみ使用する。P26短幅整理は旧12葉の範囲と厳格条件、全祖先Cap、最新Capを保持。今回は全葉の幾何閉鎖なし。
- smallDeficit：受理 `small_deficit_p26_iff_rank_top0225` により e=ab−r を添字として、1≤e<ab・e≤3b、lo_e≤hi_e、実P26 hi_e∧Cap P26 hi_e のみ。lo_e=max(b+1, floor((ab−e−1)L/(e+1))+1)、hi_e=min(Upper−1, floor((ab−e)L/e))。lo_e>hi_e なら該当rank空。定理は祖先Capだけの不成立を実切断と混同せず同rank次点を使い、真の切断なら以前のGridSpanを消費する。BAND91のr=134ではhi=91で前回証明済み、ただし公式統合はrootの実検証待ち。
- firstAxes／early：P26は下側奇奇に実Geometryを適用。別担当の既祖先Spareからのeven経路と区別。小さいaのすべては閉じていない。
- outer：正短幅t=1..3は paired `outer_through_three_p22_0013` の実祖先除外。t=4奇奇には同じ実 `PureNumericRoster1858` と無条件GridSpanを新規受理。これは既祖先 `pureNumericRosterHit1858` で表せるので、P26に新cutを足す前に実型の消費・先祖への読戻しを優先する。t≥5およびc≤Lはここで閉じない。
- 他9葉：P25に対する厳格範囲・幾何／受理の区別を引き継ぐ。新たな全域閉鎖なし。
確定差分：`outer_positive_through_four_p26_0225` は本物のP26で厳格・独立合格。25≤a≤47、400a≤b における L<c≤L+4 全部は既受理cutから除外済み（新公式cutは0）。c≤L・L+5≤c は未完了。
