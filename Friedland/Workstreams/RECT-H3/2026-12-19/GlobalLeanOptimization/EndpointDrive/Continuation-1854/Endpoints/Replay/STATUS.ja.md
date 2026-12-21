# HIGHER 広幅平方根枝：実際の公式除外 (18:54継続)

次を最新受理根に対して通常Lean・独立カーネルで受理した。

- RectangularH3.Backwards107.valid_higher_wide_sqrt_1828 : Valid higherWideSqrtHit1828
- RectangularH3.Backwards107.official_after_higher_wide_sqrt_1828 :
  H3Exact ↔ Ends scopeAfterHigherWideSqrt1828
- scopeAfterHigherWideSqrt1828 := afterHit scopeAfterA17FifthD9AndD71104 higherWideSqrtHit1828

Hit: 350≤b、2b<E、4E<5L、L+2f<f²、f=E−L（Nat）。旧Scopeと旧Capとの交差においてこのHitを除外する。古いD7・D9・第3ギャップA17第五群などの切断を保持する。HIGHERの全枝やH3全域の完成ではなく、公式提出もしていない。別の高欠損Case3a Validはこの合成に含めていない。

## 厳格検証・独立検証
Lean 4.33.1、-j1 -M3350 -DwarningAsError=true、strict22秒・独立17秒、既存flockおよびMemAvailable 4,450,000KiB下限。両方 exit 0。成果物・ソース・ログの一対一の対応は Verified/SHA256SUMS。

| モジュール | 厳格秒・ピークKiB | 独立秒・ピークKiB | 公理 |
|---|---:|---:|---|
| Coverage | 1.557 / 829,284 | 5.697 / 738,008 | 記録上 propext, Quot.sound 以下 |
| ThirdFiniteOverlapRecovered | 4.374 / 1,095,828 | 8.639 / 954,096 | propext |
| OfficialAfterHigherWideSqrt1854 | 5.964 / 3,063,708 | 8.945 / 2,723,408 | propext, Classical.choice, Quot.sound |

既受理の旧根オブジェクト、standalone物理Hit、広幅平方根証明はそれぞれ固定ピンを使った。CoverageおよびThirdFiniteOverlapRecoveredの新しい同名オブジェクトは、既受理の原本を改変せず、各ソース本文が先頭import行以外は完全一致する薄いoverlayとして厳格・独立検証した。両方を最優先に解決した状態で実際に公式根を消費した。詳細はIMPORT-SURFACES.mdおよびORIGINAL-OBJECT-PINS.tsv。Verifiedにない候補は受理物とは扱わない。

実測は旧結合のinterpreterメモリ超過（3,489,280KiB、5.265秒、K未実施）から425,572KiB低下し、今回の実合成が通った。推定依存closureは5,826→4,979（−847モジュール、旧オブジェクト容量74,330,152バイト分、追加0）。この静的容量差とは別に上記のRAM実測がある。CoverageだけではLean一括importを除去できないため、その単独overlayで既知のOOMを再試験しなかった。

## 再開時
新公式根のLean参照は OfficialAfterHigherWideSqrt1854。Verifiedの同名CoverageとThirdFiniteOverlapRecoveredを、記録した既受理の旧根LEAN_PATHより前に置く。前ターンの軽量化済みHIGHER経路・HigherWideSqrtScope1828は引き続き必要。旧umbrellaオブジェクトと混在させない。別の公式出口を合成するときも最新のscopeAfterHigherWideSqrt1828から開始し、旧根へ戻って切断を失わないこと。
