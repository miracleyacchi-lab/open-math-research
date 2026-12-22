# P36の実RankTop正規化（0812）
基準1d832ccde7c576bb45c82ed87e751ed66dd565dc。P36原root source 1ab5583eb45d895133d3e07807fd3c0fb978e9b9d3d7242c3c7983049a785af1、olean 0539171d4424e70f26fe734ee2240981d6f2e2e26289453c12d67ca7643aa73b。元の厳密範囲・祖先Cap・順序は変更なし。
## 受理済み実同値
`official_p36_iff_normalized_direct_boxes0812 : H3Exact ↔ P36NormalizedUnbounded0812 ∧ P36GapClosedDirectBoxes0812` (完全修飾名 RectangularH3.Backwards107)。source 7e335fb758f541eae6d8fc4a4242b793d2b735c1308a2f9a5c45bdbce21ab792、olean 48215b43ea8bb6ec8cb8cf894164126abef959f3cbaac06f9412b8538cdeecd5。初回strict2.684s/3450784KiB、audit2.356s/3415824KiB、K3.102s/3102452KiB。
実バイナリheaderを親6754 main/11715 companionから22 mainだけ増分抽出。6776 main/11715 companion/frontier0。空選択に同SHAの実入力を再構成したが、consumer再生成はstrict2.347s/3433032KiBでinterpreterメモリ例外、K未起動。初回paired合格とfresh不成立を混同しない。新公式rootそのものの更新ではない。同一失敗を再走しない。
## 実量化
Q := P36GapFreeGuard0812 a b c = scopeAfterSeven77170711 a b c ∧ c=smallRankHigh0225 a b (expected a b c) ∧ (L a b≤c → ∀t,6≤t→2*t+1≤a→deficit a b c≠t*(L a b−t+1))。各行は `Strict a b c → Q → 追加条件 → GridSpan a b c (expected a b c)`。真右端にのみ移送定理がCapを供給する。
|無限入力|追加条件|現状|
|---|---|---|
|early|c≤L+4, 3b<E|任意h奇数t4の旧Hit及びGrid合格。全称閉鎖なし。幅制限の現root合成OOM。|
|smallDeficit|E≤3b, DirectSmallDeficitInterior0812|実内点化合格。a4/a5等新整数削減、全称閉鎖なし。|
|firstAxes|L+5≤c, 3b<E,7≤a≤12|全幅葉未閉鎖。奇数seam条件付き19候補。|
|largeFirst|L+5≤c, 3b<E,48≤a|全域幾何未閉鎖。旧HIGHER条件を条件外へ転用しない。|
|smallWide|L+5≤c, 3b<E,13≤a≤24,65≤b|全t≥6・2t+1≤aの広幅等号ギャップ除外が受理。残る非等号・小t等が未閉鎖。|
|outer|L+5≤c,3b<E,25≤a≤47,400a≤b|全域幾何未閉鎖。既存OuterShiftBudget2033は実packet/slot/deliveryの全供給が必要。|
有限入力は a≤b、4≤a、0<r<a*b、lo≤hi、c=hi、L+5≤c、3b<a*b−r、実Scope、全等号ギャップ非成立を満たす真右端だけ。三箱：
1. 13≤a≤24,b≤64,r≤1343（旧smallLower/smallUpper34/35）
2. 25≤a≤47,b<4a,b≤187,r≤8227（旧centered/upper47）
3. 25≤a≤47,4a≤b<400a,b≤18799,r≤827155（旧braid/projective）
上限箱は実live点数ではない。全称葉閉鎖は0。旧13葉と同値の6無限入力＋3有限箱。局所有限証人と一般定理を区別する。
## 実内点化
`p36_small_deficit_interior0812`: Strict,実P36,真rank top,E≤3b → DirectSmallDeficitInterior0812:
b+1<rankLow、E=L+s又は2L+s (0<s<L)、c=rL/E（Nat除算）、rL%E < (r%a)*L(b,c) と <(r%b)*L(a,c)、0<E%a,0<E%b。
`p36_no_second_excess0812` actual P38祖先消費、E≠L+2。
`p36_case3a_half_excess_bound0812`: 実P36,13≤a,E=L+s,2(a−2+s)≤b ⇒ s<10。
`p36_higher_sqrt_excess_bound0812`: 実P36,350≤b,E=L+s,2b<E,4s<L ⇒ s²≤L+2s。
第1帯p=a*s*(s+a−2)の厳密剰余算術、s≥3,p<Eの旧Remainder Hit証明は独立合格。named P36との直接追加合成はstrictメモリ停止。別々の受理と実合成未受理を区別。
