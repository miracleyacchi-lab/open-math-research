# HIGHER sqrt / no-discount: 保持記録から真正な原標点の normal frame まで

Lean v4.33.1、`-j1 -M3350 -DwarningAsError=true`、既存の shared flock、
MemAvailable 4,450,000 KiB 下限を維持。別プロセスの stock `leanchecker -v`
で独立検証。既合格のモジュールを再実行しない。

| 新規受理モジュール | 適用範囲 | 厳格 / 独立（秒） | ピーク（KiB） |
|---|---|---:|---:|
| `HigherRetainedPrescribedPlanes1139` R3 | 私有セルを補い、共有セルを一値とした一つの配列に指定全接平面の独立基底を置く | 2.766 / 2.802 | 2,429,772 / 2,101,196 |
| `HigherRetainedNormalTarget1139` R2 | 任意の独立 normal frame を、上の一つの配列の各標点行列の正確な核にする | 2.387 / 3.046 | 2,428,872 / 2,101,792 |
| `HigherRetainedRawCoordinate1139` R2 | 真正な同じ raw Φ の保持データが、各元の投影接線を正確に張る。対角は同じ原 radial | 2.438 / 2.842 | 2,428,800 / 2,101,464 |
| `HigherRetainedNormalRawReadback1139` R2 | 同じ真正点の retained normal frame を原 raw pair-normal kernel に戻し、一つの座標行列で Q の全係数を保持 | 2.522 / 2.743 | 2,429,960 / 2,103,476 |
| `HigherRetainedSchubertPolynomial1139` R3 | 指定した full normal frame 上の非零 Q から、同じ literal retained 配列の pivot を用いた非零多項式を作る | 2.652 / 2.897 | 2,445,348 / 2,105,084 |

公理は標準三公理のみ。成功ログと .olean は同じフォルダで、失敗は再利用しない。
ソース SHA-256：

```
0f2125e331f671fdb958c5477eb6732c4de21c25718e5fb3c235622bff48944f  HigherRetainedPrescribedPlanes1139.lean
63642425f33fb331cde6ed0188af9c044a04c35566e0cb243b393c656106e9de  HigherRetainedNormalTarget1139.lean
820896366d11dc6505139745972301509030e7688b8311955be3824e158c0514  HigherRetainedRawCoordinate1139.lean
e23986c2547c52fd47d842456ae90fbeb226944f6a3d929b0683510f1a6ca15e  HigherRetainedNormalRawReadback1139.lean
3c4e4cd37e6f4018f45298662622dc38375fe65bcd5959a40b4ed6e81ea55604  HigherRetainedSchubertPolynomial1139.lean
```

## 残りと次の実消費

1. 受理済み `HigherRetainedSchubertPolynomial1139` は指定した injective
   normal frame A で eval(A,Q)≠0 なら、保持セル座標の非零多項式 P を取る。
   任意の非零 Q から A を取る最後の `HigherRetainedSchubertReach1139` は
   R1 ordinary elaboration の2箇所（Infinite ℂ と行列の definal 展開）
   を修正済みだが未再検証。証明は Q と各 full-frame pivot の積の評価。
   `HigherRetainedNormalRawReadback1139` の hNinj は P の
   非零 pivot または実際の接線次元 L から range rank f を計算して得る。
2. 真正 hU は、この非零テストを、実際に独立な r 個の純積径が
   全 kernel となる保持配列で打つこと。共有セルを再標本化せず、
   同じ 3 行固定射影・差分固有値・元ラベル・spare slots の上で行う。
   私有平面の同射影実現とスカラー負荷は受理済み部品だが、この joint
   dominance の終端はまだ供給していない。
3. hU が供給した原 raw フレームを
   `actual_schubert_guard_of_physical_raw_reference` に渡す。
   他の非零 normal／outside／radical guard を**同じ原多項式環**で
   交差し、`actual_case3a_schubert_at_literal_support` の reach へ渡す。
   native 同一点の Formula4 に必要な k(L−w)s≤pH を得るのはそこである。

算術は凍結 `higher_third_sqrt_reserve`（b≥203）を使用可能。h=3、k≤T
より 4k≤b、L≥b、4E<5L より、目標保持配列の仮定 2k+E<2L を満たす。
紙面の b≥350 主枝に適用する場合、この弱い方の算術仮定で足りる。
動く Z/P、無条件 GridSpan、公式根の新受理はこの報告には含まない。
