# Central X.2 10:12 — 物理入力の担当記録

- §8.38, Eq. (69): `easy_actual_slots_onto0945` の前回Strictは再走せず独立Kのみ補完。元の基本ラベルでの同一 `Y,s` と一次差分を使用し、固定された例外列の商で張る。 `easy_actual_weight_witness1012` は `#Q−1≤d≤#F−1` の下で、余りを実基本ラベルで補って必要な基点差分を含むd次元和ゼロのWを作る。`easy_literal_exceptional_witness1012` は基底を元ラベルに持ち上げ、実Eq. (69)の行群と固定例外列のみで全体を張る具体的局所配置を選ぶ。各所有者を同じ元の物理配置・固定H₀に指定し、`W′/D*` の割当および二次非消滅込みで `hPhys` とする段階は残る。
- §8.5, Eqs. (71)–(72): `X2NearZeroPolynomialRead0945` で割った式の物理零点を読み、`X2NearThirdKernel0945` で同じ実第三標点から数値ベクトル `X/W/F`、同じ `N=T_z^⊥` と漸化式を抽出。`near_conormal_zero_of_original_coefficients1012` は、全ての番号付き・リンク付き・最終収縮がゼロ、同じ第三軸評価が単射、同じ第二軸上の該当行が生成、を入力として元余法線がゼロとなる。局所第三消去だけから全行に対する余法線消滅は言えない。
- 未供給の核心：実の第二軸行／第三ラベルから、固定H₀を保つ同じ物理チャートで各パス・共有ラベルを本当に実現すること、全開始値がゼロとなるη=0の同一点非零ピボット、及び元の係数行列への全行読戻し。別の抽象Gram/Jordan枠での単射を元接行列に移すことは不可。元の最終引数は `hker : Function.Injective (R.map (eval 0)).transpose.mulVec`（X2OrderedRectangularLift0945.lean）。元の閉鎖・無条件GridSpan・公式切断は未達。
- Lean 4.33.1、`-j1 -M3350 -DwarningAsError=true`、Strict22秒、独立leanchecker17秒、単一共有flock、MemAvailable 4450000 KiB。受理SHAは各 `log/*.accepted`。数値候補、失敗ログ、未検査ソースは受理アーカイブに混ぜない。
