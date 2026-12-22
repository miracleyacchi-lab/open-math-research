# P25の正準13葉監査（01:43最終）
P = scopeAfterEvenOwnerTwoAlt0143、RectangularH3.Backwards107.official_after_even_owner_two_alt0143 : H3Exact ↔ Ends P。旧P37/P38・G9/BAND pilot/D2/CENTERED157、P1–P24の実afterHitを保持。各行の目標は ∀ a b c, Strict a b c → P a b c → Cap P a b c → Pieceの当該条件 → GridSpan a b c (expected a b c)。L=a+b−2、E=deficit、Strict=4≤a≤b<c<(a−1)(b−1)、Cap P は c+1<Upper a b → P a b (c+1) → expected a b (c+1)≠expected a b c。afterHit P hit = P∧Cap P∧¬hit。旧全祖先Capと最新Capを保持し、葉は非排他的。
|葉|Pieceの付加条件|P24で真に供給済み・未供給|
|---|---|---|
|firstAxes|a≤12|D2全第2欠損、P4–P21の短幅・固定点除外を固定。first_six_routes0013 はa≤6をearly/smallDeficitへ厳密再配分。両幾何入口の完了が必要。6,7,13はP21で消費。(5,5,7;12) P23、a5/a6偶幅短枝 P24実cut、a7奇幅t4 (m≥46) P22固定。|
|largeFirst|48≤a|旧HIGHERと高欠損Case3a等のcut維持。V24 §8.15/17/21/22の全実rank witnessは未供給。新短幅一般cutの交差のみ、全閉鎖なし。|
|smallWide|13≤a≤24,65≤b|偶奇混合G9広幅の予算成立域はP0でcut。t<6、予算・gap外のG7/G8/G2と実配送が残る。|
|early|c≤L+4|P6–P24短幅cut、Spare/AllFour/Matching。c≤L、rank gate補集合、t=1..4の未覆残りを実証人で閉じる。|
|smallDeficit|E≤3b|D2、Case3aの受理範囲を固定。BAND91 (13,13,91;134) はP24実生存、42/42・4/4物理GridSpan済み、公式未統合。|
|smallLower|13≤a≤24,b≤64,L+5≤c,c+6≤2L|旧wing・387・Pencil etc維持。付録Sの整数割当と同一元接行列への実読み戻しが残る。|
|smallUpper34|13≤a≤24,b≤34,2L≤c+5,3b<E|元の独立代表と共通実支持・全rankを供給。短幅の新cutを全域へ外挿しない。|
|smallUpper35|13≤a≤24,35≤b≤64,2L≤c+5,3b<E|上と同様、幅35境界を厳密に保持。|
|outer|25≤a≤47,400a≤b|正短幅t=1..3の空性受理、t4偶owner quotaのみ。早期出口の重複でouter全域cutではない、t≥5・c≤Lを別の実rankへ。V24 §8.15の通常/遠側配送を全条件で供給。|
|braid|25≤a≤47,4a≤b<400a,L+5≤c≤L+b|原satellite parking/共通対配置の最終全rankが未供給。|
|projective|25≤a≤47,4a≤b,L+b<c|原共通コア・同じラベルと全配置の商埋めが残る。pure roster必要条件では空性証明できない。|
|centered|25≤a≤47,b<4a,L+5≤c,c+6≤2L|CENTERED157、固定2点、quota cut維持。中央X.2星なし短枝同一実H0を受理、全混在raw global Hall/h0/hReadの実証人未供給。|
|upper47|25≤a≤47,b<4a,2L≤c+5|117鍵を含む実配置・標数0への正式な輸送が残る。外部数値だけで閉鎖しない。|

P24最新実縮約 official_p24_reduced0058 : H3Exact ↔ ReducedLeafInputs0013 p24Guard0058。全13葉閉鎖0。early/smallDeficit先行、他11葉にL+5≤cと3b<E、firstAxesは7≤a≤12、projectiveにb<400a。全祖先Cap保持。P24公式除外2つの差分はP23/P24-RESULT参照。BAND未cut。

P25早期偶所有者t2を実cut。BAND91は未cutで最新P25の実liveを別receipt確認。旧記述P24に対する最新追記を優先。


01:43確定差分: 最新P25、今回cut 1。全13葉閉鎖0。新j slot/実H0 native rank adapterは条件付き実幾何、全同時配置・全Hall/h0/hRead未供給。偶所有者t2の一般配置と(4,14,18;30)の旧P24実生存を保存。最新根に対する実消費のみcut計上。

## 02:25以降の差分（P25を固定）
smallDeficit の添字を残存する同rank右端 (a,b,r) に変換する。r=expected、E=ab−r。4≤a≤b の下、0<r<ab、(a−3)b≤r、lo≤hi が算術適用条件：
- lo=max(b+1, floor((r−1)L/(ab−r+1))+1)。
- hi=min(Upper−1, floor(rL/(ab−r)))。
- lo>hi の場合、この r に対する Strict 入力は空。
- 必要な実証人は、文字通りの P25 a b hi ∧ Cap P25 a b hi 上の GridSpan a b hi r。任意の現在の c の Cap を無条件に移送せず、P25 の88個の既受理 Valid の実列を利用。実Hitには既受理の幾何証明を使い、祖先Capだけで落ちた場合は同rank c+1 の存在を使う。最後に既存の SpanAt 射影から下側の GridSpan を復元する。H3Exact/Endsを仮定しない。
- 上の添字圧縮そのものは新しい GridSpan も公式切断も供給しない。13葉のうち smallDeficit の必要証人の表現だけを縮約し、他の12葉はこのレーンから変更しない。P25上のBAND91生存および既に証明済みの個別 GridSpan と、公式cut受理は別。
- 例として BAND91 の (a,b,r)=(13,13,134) は hi=floor(134·24/35)=91。前回受理の個別 GridSpan はちょうどその右端証人であり、一般の未供給証人や公式統合とは混同しない。
