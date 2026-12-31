# U2 第4段：GridSpan 5 18 30 53（形式01）の無条件証明

## 結果
- `RectangularH3.ClaudeU2.g01 : GridSpan 5 18 30 53`（ClaudeG01.lean、main 系統）
- 公理は propext, Classical.choice, Quot.sound のみ。厳格設定で全件コンパイル、全モジュール leanchecker -v rc=0。
- これで 8 形式（g01〜g08）はすべて証明済み。`r1324 g01` により R は `secondPort1113 (after1324 S)` に帰着。

## 証明の道筋
原始周期定理 `Gale.u2_the_true_original_primitive_period_..._dec26` を j=13, q=30, m=0 で使う
（13·53=689 ≤ 30·23=690）。必要な群は
- M2TruePeriodGroup 5 18 53 13 30（G13Group.grp）
- M2TruePeriodGroup 5 18 53 1 0（空、ClaudeG01.emptyGroup）
- (53−30)%13=10, 30·10/13=23 より M2TruePeriodGroup 5 18 53 10 23（G10Group.grp）

M2TruePeriodGroup の定義には点数 n ≤ b の制限がない。このため Thm 6.59 の構成（n ≤ b）を経ずに、
GaleDirect を有限体証明書で直接示した。数え上げは 30·16=480 ≤ 13·37=481、23·16=368 ≤ 10·37=370。

## 証明書の仕組み（ClaudeGaleFrame）
- 各点 t の局所制約行列 L_t（53+5+18 行 × 90 列）について、U_t L_t + P_t S_t = I（mod 251）を詰め込み数字で検査
  （localOK）。これから F_t = P_t (F_t の自由座標16個) が出る。
- 縮約 Gale 行列 Ĝ（選んだ n·16 行）の逆行列 W について W Ĝ = I（mod 251）を検査（galeOK）。
- 以上から ZMod 251 上で GaleK（GaleDirect の体一般化）が成り立つ。
- 整数係数の連立系 sysZ について、ZMod 251 上の単射 → 階数 = 列数 → SmallW.modRank で ℂ 上の階数へ →
  転置の全射 → ℂ 上の単射 → GaleDirect（liftC, group）。
- 詰め込み数字の算術（base 2^32, clip, eqPacked, readRow）は U2 パッケージの Digits1251/Mask1252/Fast1253/Inverse1254
  を名前空間だけ変えて複写（ClaudeCertBase）。main 系統で small 系統モジュールを読まずに済ませるため。

外部計算（tools/cert_gen.py、乱数種 11, 12）は証人の生成だけに使う。等式はすべて Lean カーネルが検査する。

## ファイル
- lean/: ClaudeCertBase, ClaudeGaleFrame, G13（データ）, G13L, G13G（検査）, G13Group, G10 系, ClaudeG01
- certs/: 証人 JSON（SHA-256 は SHA256SUMS）
- tools/: cert_gen.py（証人生成、再実行で同一バイトを確認済み）, gen_gale.py（JSON → Lean）, mk.sh, check.sh
- records/: 各モジュールのコンパイルログと leanchecker ログ、build.times, check.times

## 再現
1. LEAN_PATH は第1段 ENVIRONMENT.ja.md の main 系統（lp_main）＋この lean/ フォルダ。
2. 順に ClaudeCertBase → ClaudeGaleFrame → G13 → G13L, G13G → G13Group → G10 → G10L, G10G → G10Group → ClaudeG01
   を `lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000` でコンパイル。
3. `leanchecker -v M` を各モジュールに（records/*.kernel.log）。所要は G13L 93秒、G13G 71秒など、合計約6分。

## 次段
g01 は main 系統の定理なので、R（small＋JoinedClaudeA）で使うには JoinedClaudeA への追加移送が要る。
この移送と、after1324 の残り（主に d ≥ b−a+2 の高欠損域）の証明を続ける。
