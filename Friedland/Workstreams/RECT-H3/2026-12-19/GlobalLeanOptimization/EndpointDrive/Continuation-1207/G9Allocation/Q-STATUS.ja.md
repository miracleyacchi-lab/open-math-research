# 12:07継続　G9の元Q転置・読戻し
- 受理済みの ThirdG9PureSingletonTail1057、ThirdG9NativeSpecialHeadTag1057、ThirdG9NormalizedConormal1034 等は変更・再実行していない。特別単独受信先の hLocal は担当 alloc が同じ元時系列タグから閉じる。こちらは二受信先の Q のみ。
- 同じ元生座標点 p において Q は J×I（元右、元左）であり、双対は w(σ(inr i),τ(inr j),Q)。通常列の if rev then (x_l,y_k) else (x_k,y_l)、物理的な特別4列 (xα,yα),(xβ,yβ),(xα,d_y),(xα,yβ) を固定。d_y は実速度スロット。別途の生座標・別の所有者や順序へ差替えない。
- QActualQuotient → QRawPayload → QNormalizedOriginalTests → QActualSliceZero: 元所有者2族の annihilation、両ピボット、全原列の検査および同一点 Q 正規化全射を渡して元slice=0。これらは条件付き読戻しであり、Qの正規化全射や全体 hLocal の供給とは別。
- 正規化全射には元 hPay と同一タグの hEdges を消費し、追加列の元物理供給およびP/Q共通点での両sliceの消滅と橋の解除が引き続き不可欠。奇数／混合全域、一般 G9 GridSpan、公式 cut の完成とは数えない。
- 検証は root の既定 1207 共有キューのみ。下記の受理ログがあるもの以外は未受理ソース。

正確な階数入力: 既受理 `g9_actual_normalized_rank1034` の Q 側で `I:=JQ, J:=IQ`。正階数 ≥2 ごとの `G9NormPay1034` は任意の該当 M/物理 X,Y/V,W、非零スケール a、実pivotと元 `G8GuardedLedger2342` に対し
`r*(card JQ+card IQ-r)-1 < (∑ j, cost j)+min 4 (r+1)`
を要求する。これと `hNum : card JQ+card IQ-2 < s` 及び同一元時系列 hEdges がなければ、Q 正規化全射を供給したとは数えない。全射が得られた場合は既受理 `g9_normalized_pair_point0945` が同じ原配置で二つのrankと分母を同時に選択する。次いで二つの実双対sliceを消して元列の rank とδ≠0に戻す。出典監査は既存 `h3-publish-0453/G9Physical/STEP-C.ja.md`。

`hNum` の算術には既受理 `g9_normalized_rankone_margin1034` を再利用（`L+2=a+b`、`R+t*(L-t+1)=a*b`、`4≤t,2t+1≤a,b`、`s=R-u-3` と `card JQ+card IQ=(a-u)+(b-u)`）。残るのは、実排除3原ラベルの相異性・所有者集合外・同一 chronology から得る正確な個数であり、新算術／根拠なしのラベル削除ではない。

## 12:20凍結時の再開順
1. 受理済み owner/slice 定理のSHA照合のみを実施。再走不要。
2. `ThirdG9QActualQuotient1207` R1（旧R0の無効な dot-product field notation を Matrix.mulVec に修正）と `ThirdG9QRawPayload1207` R3（既受理 raw eval を成分定義へ rfl で接続）を先に検証する。R0/R1の RawPayload は定義展開型不一致、R2チケットはR3に置換済みで検証前SHA不一致。どれも数学的反例・独立失敗ではない。
3. 両モジュール受理後に `ThirdG9QNormalizedOriginalTests1207` → `ThirdG9QActualSliceZero1207`。Qの4実列と通常列に、原Pマスクが零又は同じ原P所有者因子により消えることを、同じ物理配置で供給する。Q側の払帳 `G9NormPay1034` は別義務。全体 GridSpan・公式除外は0件。
