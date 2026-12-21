# G9/G2 §2: 根基層の実 rank と同一の橋ラベル

`star-boundary-routing/PROOF.md` §2 と同じ
`(xβ, xk, v, yβ, yk)` を使用する。座標の定義上、
`g2FourRows F (xβ,v,xk,yβ,yk)` は
`(F xβ yβ, F xk yk, F v yβ, F xk yβ)`。
右根基・非左根基では旧合格の実 rank は (r+1)。従って (r=2)
なら3条件であり、独立な4条件とは扱わない。左根基・非右根基と
両根基の実 rank の目標はそれぞれ (r+2,2r)。
同じ橋の移動を両所有者に使用し、根基条件によって元の積が
同じパラメータで割れ、交差極限が別々の所有者を評価する。

ここでの rank は固定形の制約写像の像の次元。可変 rank-(r)
形の incidence の射影と G8 による普通グラフの階数損失、
全受信先の同時非消滅、元の全実接写像の全射性は別義務である。
新しい無条件 GridSpan や公式除外は主張しない。

## 合格記録

`ThirdG9G2RadicalRanks1226` は Strict 3.175 秒・2,292,308 KiB、
独立 3.749 秒・1,974,984 KiB。四宣言すべて標準3公理のみ。
`g2_left_radical_range_finrank` は (F(e,y)\ne0)、`range F`
の有限自由性を用い、`finrank K (range (g2LeftRadicalConstraints F y))
= finrank K (range F)+2`。
`g2_both_radical_range_finrank` は両範囲の有限自由性及び右空間の
有限性を用い、`finrank K (range (g2BothRadicalConstraints F))
= 2 * finrank K (range F)`。
`g2_original_roster_left` と `g2_original_roster_right` は
根基条件と元の4件のスカラー方程式を文字通り結ぶ。

`ThirdG9G2SourceBridge1226` は Strict 2.900 秒・1,889,508 KiB、
独立 2.987 秒・1,618,064 KiB。`propext`、`Quot.sound` のみ。
`g2_source_bridge_radials` は (P(xα)=0, Q^{flip}(yβ)=0)
から両者の同じ動径ラベルの積が (t) を因子とすることを、
`g2_source_bridge_cross_limit` は同じ根基条件のもと
((P+Q)(xα,y_k)=Q(xα,y_k)) と ((P+Q)(x_k,yβ)=P(x_k,yβ))
を示す。共同原配置からの橋の実現と全接写像の単射性は未供給。
