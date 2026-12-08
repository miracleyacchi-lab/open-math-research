# Friedland H1: proof and submission record

## 状態

- 確認日時: 2026-12-08 21:33 JST
- 候補: 98ファイル（還元25、証明73）。全件static lint合格。
- 局所検査: Leanで仮定なしのH1を検査済み。最終定理の公理監査も合格。
- 公開反映: 今回の全候補の公開反映をreadbackで確認済み。
- 最後に確認したfork commit: `ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f`。
- 提出PR: [227367](https://github.com/lefttosolve2/open-math-agents/pull/227367)
- 公式受理: H1の受理は未確認。非seven H2の4子命題は未証明。
- 現在のsource-set SHA-256: `598aaa21ad5415444eb8f51bfab90600c1adebdef9fec4ec0885f64d07660fb9`。

## 正確な命題

対象のH1は、全ての自然数m≥7について、r=ceil(7m²/(2m+5))、D=14m²+1としたとき、
有界整数の因子x:Fin r→Fin 7→Fin D、y,z:Fin r→Fin m→Fin Dを任意の複素テンソルTに先立って固定し、
元の三つの接空間項によって全てのTを表せるという命題である。因子とTの量化順序を保持する。
平方種子は7,8,9,10,15,28,85、境界は9,10,15,28,85の12入力を使う。
幅28の平方種子は同じ固定因子のGF(2)基底像5488本を64葉で示し、全てを集めてから複素数体へ移す。
局所Lean検査、公開反映、PR作成、公式受理は別々の状態として記録する。

全幅への拡張は `FriedlandH1Core.seven_square_spans_of_seeds` に従う。
共通のCross証明と各出発点の平方種子・境界証明から、幅を2、項数を7ずつ増やす。
切り上げ式との一致もLean内で証明し、次の範囲で全てのm≥7を覆う。

| 幅の範囲 | 出発点 (m,r) | 得られる項数 |
| --- | --- | --- |
| m=7 | (7,19) | 19 |
| m=8 | (8,22) | 22 |
| 奇数9≤m≤13 | (9,25) | (7m−13)/2 |
| 奇数15≤m≤83 | (15,45) | (7m−15)/2 |
| 奇数m≥85 | (85,289) | (7m−17)/2 |
| 偶数10≤m≤26 | (10,28) | 7m/2−7 |
| 偶数m≥28 | (28,90) | 7m/2−8 |

さらに `FriedlandH1GridBridge.bounded_of_witness` が、有界整数因子の結論へ移す。
接空間行列の非零小行列式の多項式次数は高々2·7m²であり、各座標を
0,…,14m²から選ぶ格子で非零値を取ることを示す。このためD=14m²+1という
元の有限型の範囲と、因子をTに先立って固定する量化順序が得られる。

## 検証と再現

今回の全候補の一覧・hashはBATCH_MANIFEST.json、依存関係はFORMALIZATION_INVENTORY.jsonにある。
RESUBMIT_VERIFICATION.jsonには最後の公開commitから準備済み版を再現する完全なpatchを保存している。
patchのSHA-256と、別indexへの適用で得たGit treeが準備済みtreeに一致することを検査済み。
公開反映が未完でも、既存の公開commitとこのpatchから準備済みソースを復元できる。
認証情報は含まれない。files/の旧9源と従来の2本のpatchは歴史資料として変更していない。
