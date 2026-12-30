# R に残る仮定の列ごとの記録

対象は受け渡し型

```lean
S := U2Sector40.trim1112 (Reduction980.tail1098 U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094)
R := Reduction980.secondPort1113 (Reduction980.after1267 S)
```

（名前空間 `RectangularH3` を省略）。以下は検査環境で `#print` と定義の再帰的な展開により読み出した本体で、手で書き換えていない。全体は `defs/unfoldA.log`（after1267 側、551定義）と `defs/unfoldB.log`（S 側、15定義）にある。展開に使ったソースは `defs/UnfoldA.lean`、`defs/UnfoldB.lean`。

## 1. 結論側の形（RootPortSecond198）

`secondPort1113 P := YearEnd.RootPortSecond198 P` で、次の全称命題。

1. `Strict a b c`（4≤a≤b<c<Upper a b）
2. 階数上端の守り `ScopeRankTopGuard0711 P a b c := P a b c ∧ c = smallRankHigh0225 a b (expected a b c)`、ただし `smallRankHigh0225 a b r = min (Upper a b - 1) (r * L a b / (a*b - r))`。**同じ階数の区間では右端の c だけを示せばよい**（補題3.2に相当する絞り込みが型に入っている）。
3. `deficit a b c ≤ 3*b`
4. `L a b + 5 ≤ c`
5. 否定された12個の既証明点：band91Hit0013, fiveGap5SevenHit1338, halfRemainderHit1520, evenTwoRowSlackHit1520, oddTwoRowSlackHit1550, unitRemainderHit1550, partialRemainderHit2101, freePeriodRemainderHit2135, twoSlotPeriodHit2135, hybridRowPeriodHit2135, arbitraryColourPlanHit2135, effectiveFloorRawPeriodHit560185
6. `CurrentP71.hard a b c (expected a b c)`：`¬(E%a=0 ∨ E%b=0 ∨ pencil a b c r ∨ pencil a c b r ∨ pencil b c a r)`、pencil は `Gate ∨ OddGate2320 ∨ MixedThreeGate2342`
7. 結論 `GridSpan a b c (expected a b c)`

## 2. 範囲 `after1267 S` の列（外側から）

`rest1160 P X := X ∧ ¬P`。E=deficit、d=E−L。

| 列 | 定義 | 由来 |
|---|---|---|
| A1 | `¬active1267`（a=5 の 501≤b≤5d∧3d+30≤2b、価格 k=9,7,6、a=6 の 2d+7≤b∧(501≤b≤4d ∨ 価格 k=7)） | after1267 |
| A2 | `b<25000 ∨ last1267`（a=5→2b<3d+30、a=6→2b≤E+4） | after1267 |
| B1 | `¬usableStrongZ`（usableZ: pay5Z..pay8Z, middleZ、strong5Z） | afterStrongZ |
| B2 | `b<25000 ∨ leftStrongZ` | afterStrongZ |
| C1 | `¬ready1241`（0<d ∧ ThirdV.Corr715） | after1241 |
| C2 | `b<25000 ∨ wideLeft1240`（a≤6∧b<6d ∨ a=7∧L<2d∧2b≤E+4 ∨ a=8∧14b<5E∧c+6≤2L） | rest1240 |
| C3 | `5≤a` | remaining1232 |
| C4 | `¬done1161`（extra1160 ∨ wide1161） | before1241 |
| C5 | `¬paid1127` | thin1127 |
| C6 | `keep1117` | narrow1117 |
| S1 | `¬high1112`（range1112 ∧ (a−2)(E/d)<E%d） | trim1112 |
| S2 | `¬extra1105` | trim1112 |
| S3 | `¬further1094` | tail1098 |
| S4 | `¬residue1095`（25000≤b ∧ …） | tail1098 |
| S5 | `b<25000 ∨ ¬bounds1086 a d E` | tail1087 |
| S6 | `¬region1086` | tail1075 |
| S7 | `E < d*d` | tail1075 |
| S8 | `tail1034`：`base1030 ∧ ¬squareScope1030 ∧ ¬range1030 ∧ ¬band1017 ∧ ¬shortWidth1034` | tail1075 |

base1030 はさらに旧版の U2 範囲（`thin (Charge101.unmet Unified93.second)`、shortSecond、tighter996、sharp1002、sharp1010、broad1010）を含む。これらの中の多数の Hit 述語（331件）は既証明点の除外で、結論側の仮定を弱めない。

## 3. Lean で証明した範囲分割の網羅性

`lean/ClaudeSplit1267.lean`（small 系統、Cut1267 の上で厳格コンパイル済み）

```lean
RectangularH3.Reduction980.ClaudeSplit.split (S : Scope) :
  secondPort1113 (after1267 S) ↔ Block5 S ∧ Block6 S ∧ Block7 S ∧ Block8 S ∧ Block14 S
RectangularH3.Reduction980.ClaudeSplit.splitB (P : Scope) :
  secondPort1113 P ↔ secondPort1113 (part (fun _ b => b < 25000) P) ∧ secondPort1113 (part (fun _ b => 25000 ≤ b) P)
```

`BlockK S := secondPort1113 (part (fun a _ => …) (after1267 S))` で、条件は a=5、a=6、a=7、8≤a≤13、14≤a。a≤4 は列 C3 により空であることも `five_le` で証明した。`mono` は範囲を狭めても port が保たれることを示す補題で、守りは c の条件しか加えないので一般に成り立つ。

## 4. 未解決の判定

範囲述語の多くは決定可能インスタンスを持たず（`#synth Decidable` は全て失敗）、個々の点が R の範囲に入るかを機械的に評価する手段はまだない。以下の残件は上界として扱う。
