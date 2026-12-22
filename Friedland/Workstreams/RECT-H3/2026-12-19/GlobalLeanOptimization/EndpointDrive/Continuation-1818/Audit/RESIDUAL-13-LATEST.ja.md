# 最新の正準残存13葉
最新公式根 `RectangularH3.Backwards107.official_after_p38_wide_g9_centered157_1818 : H3Exact ↔ Ends scopeAfterP38WideG9Centered1571818`。源256141e4…、実olean32d9038d…、空選択再現同SHA。P := scopeAfterP38WideG9Centered1571818。残存義務は各葉で `Strict a b c ∧ P a b c ∧ Cap P a b c ∧ Piece条件 → GridSpan a b c (expected a b c)`。
`g9_wide_budget_native_scope_exact1818` を受理。Strictの下で
P a b c ↔ scopeAfterG29D2Both0203 a b c ∧ Cap scopeAfterG29D2Both0203 a b c ∧ ¬thirdG9WideBudget1818 a b c ∧ ¬centered157Hit1818 a b c。
最新 Cap P は別条件であり削除不可。旧祖先CapもP38内で全保持。さらにP38のno_second_deficit…の直接適用によりE=L+2は全葉で空。
元Coverage.partitionが全整数を13種で被覆するが、一般葉は排他的ではない（G9三切断には別途一意性・非重複の受理済み証明あり）。E=deficit a b c、L=a+b−2、R=expected a b c。

| 既定葉 | 正確な条件 | 現行Pでの差分と未供給義務 |
|---|---|---|
| firstAxes | a≤12 | 第2欠損層全域空（D2(4,27,72;77)新公式cut、前回42566はP37祖先）。SIX_ONE祖先維持。他の第2欠損以外は一般実配置・残存算術未閉。 |
| largeFirst | 48≤a | 新規除外で確認した全域閉鎖なし。V24 8.15/8.17/8.21/8.22の実rankと適用域を区別、上側配置未供給。 |
| smallWide | 13≤a≤24, 65≤b | 共通wide G9 budget全域が真の公式cut、三領域互いに非重複。偶(13,101,117;671)、奇(13,130,151;874)、混合(14,117,155;894)各cut直前liveを受理。残りはt<6、狭幅、gap不一致、予算不成立等の補集合；全葉閉鎖ではない。 |
| early | c≤L+4 | 第2欠損空。c≤Lおよび短い正側の元配置を残す。既存Pencil/Spare/Matchingの祖先cutは再証明しない。 |
| smallDeficit | E≤3b | BAND91(13,13,91;134)はG9とCENTERED後の実P∧Capでlive。95のrank135と異なる。第2欠損空、Case3a/HIGHER/D7/D8/D9祖先cut維持。実pair・腕・42窓のBAND91を別に消費する。 |
| smallLower | 13≤a≤24, b≤64, L+5≤c, c+6≤2L | A17等の祖先cut保持。未証明の一般実rankと配分。 |
| smallUpper34 | 13≤a≤24, b≤34, 2L≤c+5, 3b<E | 旧BAND pilot等を追加計上しない。全域上側実rank未供給。 |
| smallUpper35 | 13≤a≤24, 35≤b≤64, 2L≤c+5, 3b<E | b=35境界を保持。実上側配置未供給。 |
| outer | 25≤a≤47, 400a≤b | 外側条件・短い幅・一般クォータを消費する真の実証人未供給。 |
| braid | 25≤a≤47, 4a≤b<400a, L+5≤c≤L+b | 外側/内側を区別。既受理局所rankの共通配置と一般出口未供給。 |
| projective | 25≤a≤47, 4a≤b, L+b<c | 既受理実標点と部分証明から同一配置で全rankを供給する義務。 |
| centered | 25≤a≤47, b<4a, L+5≤c, c+6≤2L | 旧7幅＋新CENTERED157を祖先/新cutとして区別。新実点(25,76,157;1166)はG9後liveかつ固定GridSpan→公式cut受理。残るX.2全域（固定Ui, 同一共通raw/Hall/h0/hRead）未閉。 |
| upper47 | 25≤a≤47, b<4a, 2L≤c+5 | 117鍵の同一実rank、一般上側出口未閉。中央固定点を全域化しない。 |

最終全域H3Exact未完。A=受理済み実証人適用、B=空性を証明、C=実証人があり有限条件のみ、D=実rank/同一構成不足、E=歴史受理環境の復元。今回P37/P38環境義務Eを実根で解決、復元を数学的新規cutと数えない。D2・G9wide三・CENTERED157の5述語はいずれも各直前Scopeに具体的live証人を持つ。集合の全件数・13葉の閉鎖数・モジュール受理数を同一視しない。
