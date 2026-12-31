# U2 第10段（Claude、2026-12-31）

起点：373e4ae2（第9段）。

## 1. V24Central の5定義：カーネルによる定義的同値の保証（依頼4、完了）

- 方法（lean/Audit.lean、`--run`、addDeclCore(doCheck=true)）
  1. 結合環境 JoinedClaudeH を読み込みます。
  2. U4 側の版（arch/u4/flat/Flow738.olean）の5定義を、`ClaudeAuditU4.` を前に付けた名前で同じ環境に追加します。依存する補助定数 `Piece.row.match_1` と `Packet738._proof_1` は、結合環境に既にありました。
  3. `Kernel.isDefEq` で比べます。
- 結果：帰納型 `Piece` と `MarkRow` は両版で同一の型でした。5定義すべてで `isDefEq = true` です。
- 次の5つの定理を `Eq.refl` の証明でカーネルに追加し、モジュール JoinedClaudeAudit.olean に保存しました。
  ```
  ClaudeAuditU4.eq.RectangularH3.V24Central.incoming    : incoming    = ClaudeAuditU4.….incoming
  ClaudeAuditU4.eq.RectangularH3.V24Central.sendTo      : sendTo      = ClaudeAuditU4.….sendTo
  ClaudeAuditU4.eq.RectangularH3.V24Central.Piece.main  : Piece.main  = ClaudeAuditU4.….Piece.main
  ClaudeAuditU4.eq.RectangularH3.V24Central.Piece.tail  : Piece.tail  = ClaudeAuditU4.….Piece.tail
  ClaudeAuditU4.eq.RectangularH3.V24Central.Piece.which : Piece.which = ClaudeAuditU4.….Piece.which
  ```
- 独立検査：`leanchecker -v JoinedClaudeAudit` で rc=0（7秒、replaying あり、禁止語なし）。
- これで、報告上の判断ではなく、カーネルが定義的同値を保証しています。

## 2. 統合定理（依頼3）— lean/ClaudeIntegrate.lean

- 厳格コンパイル rc=0、leanchecker rc=0、公理は3種のみです。

```lean
theorem RectangularH3.ClaudeU2.claudeU2Closed_of (hC : CentralV24)
    (hRest : secondPort1113 (after1330 S)) : secondPort1113 (after1267 S)
theorem RectangularH3.ClaudeU2.claudeU2Closed_of3 (hC : CentralV24)
    (hG1 : ∀ {a b c}, Strict a b c → G1Band a b c → GridSpan a b c (expected a b c))
    (hRest : secondPort1113 (after1331 S)) : secondPort1113 (after1267 S)
theorem RectangularH3.ClaudeU2.S_eq_S0 : S = S0 := rfl   -- S0 = trim1112 (tail1098 bounds1086 region1086 further1094)
```

- `secondPort1113 (after1267 S)` は claudeU2Closed の固定目標の型そのものです。
- 中央域の `CentralV24`（Duet）と残りの2入力が揃えば、`claudeU2Closed := claudeU2Closed_of3 hC hG1 hRest` で目標が無条件に得られます。
- 「G1・G2・G3・中央域が残余全体を覆う」ことの Lean 証明は、まだできていません。`hRest` がその内容にあたります。理由は §4 を参照してください。

## 3. G1（a=7、2b−4 ≤ E ≤ 2b+15）：既存証明の再利用では閉じないことの確定

- `G1Band a b c := a = 7 ∧ 2b ≤ E+4 ∧ E ≤ 2b+15`
- 既存の実現は二つあり、どちらも構造的な制約でこの族に届きません。
  1. **(89)／補題8.14**（Lean：`Bank29.real89` = `ratios` + `offer89`、`SmallV89.grid89`）
     - `real89` が `Feasible` から使うのは `ratios` の結論だけです。その結論には、全ての j ≠ l について配置の条件 `1 + (k−q_j)(q_l−1) ≤ a` が含まれます。
     - a=7、k=5（j=4）の場合
       - 高さ3の列を除外列 l に取ると、他の全列に q_j ≥ 2 が必要になります。そのとき高さ2の列の容量は0です。
       - 必要量は `(k−1)² + (k−1)·3·(a−k) = 40` で、容量は高さ3の列1本あたり2です。したがって高さ3の列が21本以上、つまり E+5−2b ≥ 21 が必要になります。
       - 高さ4以上の列を一つでも入れると、全列が高さ3以上でなければならず、Σq = E+5 と両立しません。
     - k=6（j=5）では、高さ3の列があると全列が高さ3以上になり矛盾します。高さ2以下だけでは Σq ≤ 2b < E+6 となり、これも矛盾します。
     - 第24版の補題8.14 の (89) も、`p_j+u_j ≤ a−1−(k−q_j)_+(d−1)` という同じ形の制約を持っています。したがって、q の選び方を変えるだけの差分の形式化では不可能です。
  2. **§7.35 の数え方／補題7.19 の K**（Lean：`ThirdV.Corr715`、ready1241）
     - `t·D ≤ b−k`（D = d+a−2）を要求するため、E ≤ 2b−K（K ≈ 4〜5）でないと使えません。
- 第24版では、§8.57 の「a≥7 でも同定理で Q≤9/4 を除き」により、この族を定理7.18（a≥7、4d≤5L）に帰着しています。
- 定理7.18 の証明（§7.43）は E ≤ 2L−2 で §7.35 の数え方、E > 2L−2 で §7.23 と (89) を使います。上の2点から、**既存の Lean 化はどちらの枝でもこの族を扱えません**。
- 次に必要なのは、第24版 §7.43 の「共通の方向に同じ値を与える範囲で写像を動かす」構成を、高さ3の列が少数（x < 20）の場合について Lean 化することです（分類4）。
- 論文の §7.43 がこの場合を本当に扱っているかについては、原稿の精査が必要です（分類5の可能性があります）。

## 4. G2・G3 と網羅性について

- census の上界は b<400（a≥12 は b<120）の範囲だけを数えています。400 ≤ b < 25000 の範囲は列挙していません。
- 残余が G1 ∪ G2 ∪ G3 ∪ CentralBand に含まれることを Lean で示すには、次の二つが必要です。
  - スコープの約120層（base1030 の内部）を算術的に展開すること
  - その範囲の全 b について、各除外条件から中央域・G1・有限部分への包含を導くこと
- 未着手です。上界モデルには、中域・低域の有限残りや、a≥12 で b<49 の高欠損なども含まれます。G2・G3 の当初の範囲だけでは覆えません。
- 有限部分を閉じる手段は、ClaudeGaleFrame.group（形式01で使った mod 251 の証明書）による形式ごとの証明書です。ただし、実際に必要な形式を確定するには、base1030 の移植が先に必要です。
