# 共通第一行と実ロスターの段階

- 共通第一行をonesとする二つの投影では、通常直線への比例係数はどちらも係数和になる。評価ラベルを和0で復元すれば、削除pivotは共同の残り行の制限と一致する。
- 奇数は一つの座標を収支調整用に残す。偶数はWが非零の座標pを選び、調整用qを別に取り、残りの行を \(x_i-W_i x_p/W_p\) とする。和0上の共同核はWの直線、j削除後のWも非零、正規化できる。独立確認済みかは下記マニフェストを参照。
- 実ロスター上の局所非零を同一E_gの共通開へ運ぶ工程と、Cauchy・通常列補完から実行列のη=0全射を供給する工程が残る。条件付き出口を無条件GridSpanとしない。
- UPPER47はraw R/D/privateと自己対の座標一致が厳格・独立済み。adjugateの分母消去と117種の完全な行列・小行列式入力は未供給。

```json
{
  "SixOneCommonFirstPivot": true,
  "SixOneOnesJointSpecialization": false,
  "SixOneParityFullPivot": false,
  "SixOneActualExactHR": true,
  "SixOneActualRawPivotGrid": false,
  "SixOneActualViaEta": false
}
```
