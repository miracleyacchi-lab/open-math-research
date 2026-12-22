# 長方形H3 22:53継続

基準 60d34186cebe5489b0a4371099901903c20cb325、P16。既保存507ファイルの全SHA-256一致、P16 root object 8fab2f402481a8baac2bad81c50b6d4b62e3f0546c9f423d86f3cec4270d819c。第4版・統合稿・V24・受理済み証跡を変更せず、旧根復元再走なし。
研究ブランチ research/rect-h3-global-lean-plan-20261219 のみ。公式提出・PRなし。Lean4.33.1/Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22s、K17s、単一lock、床4450000KiB。

## P17（新規公式除外）
RectangularH3.Backwards107.official_after_four_short_shift2253 : H3Exact ↔ Ends scopeAfterFourShortShift2253。
Hit: a=4 ∧ 8≤b ∧ c=b+3。真のP16残存点 (4,10,13;21) を実消費。幾何の偶・奇両分枝とも無条件GridSpan。既受理の pure physical transport の不使用クラスの width 制約だけを実券 i:Fin(Q j g) の存在時に局所化し、同じ原実配置を保つ。元受理宣言を上書きしない。
native/fresh同一 root object df813e8e03370c328adcf3ceaf323de25b2dc1d07c9872cafd855a94b42b1efe。6812本体/11715付属、追加12、fresh strict2.779s/3437008 KiB, audit2.094s/3396004, K2.473s/3078724、許容3公理。exact delta SHA d7239d106d12d3d754734d62e71936025437e8d32d0ee5b536f62afac62653fa。固定commit 4c7bdad4b319d6560adbecb771a5f590b49c46ce。全13葉閉鎖ではない。
## 初期経過
旧Spareの整除枝、AllFourのt=3正確rankは既切断。新たに計算した even-t3 一般GridSpan は重複であり新公式cutに数えず、残るrank補集合を区別する。P3 pure roster物理条件をH3空性と混同しない。
P16の(14,18,31;129)は正準scope/Capで実生存。pureRosterの不成立は weighted supply57<minQ総数84 を厳格Kで供給。二特殊受信先への分割配送の一般構成・正確rank gateを実装継続中。
BAND91 W25/W36/W17 の実carry追加、暫定26/42窓、終端1/4。中央星無し配置・同一原rawの判定9件 paired、全Hall/h0/hRead/全域出口は未完。純検証・保存・未検証と公式cutを区別。

## P18 追加公式除外（native/fresh確定）
# P18 2-special donor delivery, parent P17

RectangularH3.EarlyTransport46.grid_below_two_symbolic2253 {h m : ℕ} (hh : 2≤h) (hm : 2*h+1≤m) (hu : m≤h*h+h) :
    GridSpan (4*h+2) (2*m) (2*m+4*h+1) ((4*h+2)*m+h)
Exact rank iff RectangularH3.expected_below_two_symbolic2253 with same assumptions:
    expected (4*h+2) (2*m) (2*m+4*h+1)= (4*h+2)*m+h ↔ (h-1)*(8*h+1)<6*m
True P16 live (14,18,31;129), P17 nonhit transferred inside new cut because a≠4. PureNumericRoster obstruction weighted supply57 < minimum84. Each width-one donor i sends m−h to primary +3 and h+bit(i) to special 2+bit(i); legal positive chunks, exact all rows/columns, both special capacity, signed demand; same original physical plan compiled. No unsupported generic or finite-field assumption.
RectangularH3.Backwards107.official_after_below_two_symbolic2253 :
  H3Exact ↔ Ends scopeAfterBelowTwoSymbolic2253
Hit ∃h m,2≤h ∧ 2*h+1≤m ∧ m≤h*h+h ∧ (h−1)*(8*h+1)<6*m ∧ a=4*h+2 ∧ b=2*m ∧ c=2*m+4*h+1.
Native/fresh identical SHA 656da0ea91c6945926941b938cc206e7e8ed9b14a09934fe9d3b5a0951bb4f35, source 6dd0f6deabc64769b76a7fe67813bbe6a4154184527dc2e2e91061ae23927040. 6823 main/11715 companions, 11 new paired providers, 0 unresolved header/bare Lean.
Strict native 2.543s/3438256 KiB, audit2.224s/3400668, K3.176s/3082596. Fresh raw receipt:
'RectangularH3.Backwards107.valid_below_two_symbolic2253' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.official_after_below_two_symbolic2253' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RectangularH3.Backwards107.below_two_symbolic_nonempty2253' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.783 peakKiB=3440364 exit=0
'RectangularH3.Backwards107.valid_below_two_symbolic2253' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.official_after_below_two_symbolic2253' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RectangularH3.Backwards107.below_two_symbolic_nonempty2253' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.080 peakKiB=3400428 exit=0

replaying BelowTwoCut2253
wall=2.593 peakKiB=3082808 exit=0

Graph SHA256 cbeff9c2aac21b75a646dece9cf4ad8e14f35c41fdc34fa58903b1b78c8638a4
P18 exact delta SHA b4dc9280304733eeabb6824915c806cf688a3c0be2f0a50fe204d9b798c9eb9c、固定commit 0c14bb52e9f45d5486b602a0ca69fddd82167ea2。P17からの実差分で、2つの一般公式cut。数学的には元の同一物理配置から幅1送信者を二つの余分受信先に分割し、二群の合計 h² と h(h+1) を厳密に読み戻した。階数gateの狭義不等号保持。

## P19 追加公式除外（native/fresh確定）
# P19: actual odd a=5 short width
- RectangularH3.Backwards107.official_after_odd5_short_shift2253 : H3Exact ↔ Ends scopeAfterOdd5ShortShift2253
- scopeAfterOdd5ShortShift2253 := afterHit scopeAfterBelowTwoSymbolic2253 odd5ShortShiftHit2253; Hit ∃m : ℕ, 4≤m ∧ a=5 ∧ b=2*m+1 ∧ c=2*m+5. True P18 nonempty point (5,9,13;24), Scope and Cap transported from paired actual P16 through P17 and P18. Expected rank 5m+4. Real original roster shift suffices. Only firstAxes/early/smallDeficit branch, not complete leaves.
- Source SHA 4ad9673efae4a36caf4c4b2145d6716d4565cd1ded2c31c894f39b6e998ee8e1; native/fresh olean exact 7f6209fb3dc2af99022d6c8e80d22aebde45f8e63786a3599bf651c143181025. Native strict2.696s/3441720 KiB, audit2.784/3402556, K3.150/3084092. Fresh strict2.928s/3441812, audit2.165/3402728, K2.932/3085600. Only propext/Classical.choice/Quot.sound.
- Paired compact P16 liveness first_axis_5913_p16_live2253 object 5cee76c005feea8f0c9f941353d4aef8c2d420e3a0d1be5909ffe80d75e427a9. Exact P18 parent closure used; fresh 6828 main/11715 companions, five new authenticated providers, no unresolved frontier or bare Lean. Graph SHA 7fb632887403bcaa1c22f56e5b40555239c8f3902e061f01f0c281231d8b4a85, header SHA 065802915b44924965e1d5cf7408b7cff62c942bae946c97e7800856f73d3772.
P19 exact delta SHA256 87d8276339b6e6d1180a614f71cef77fcc10683d2d68782c0466b69078aa8ce5、固定commit 34739d42abebd2c36a7440435bac9855704f1f82。新規公式cut合計3（P17、P18、P19）。全13葉閉鎖0。後続候補のa7 odd t4、(6,7,13)、(5,5,7) は厳格/Kの無条件公式cut未受理。
## 物理BAND91 最新P19
fc1442a69aa67a8c2f189e614e69c9605410b1477e905405b14fa230dcc08752  Band91LiveP192253.lean
d1f72548b8a0d46b5c2c9a02b3b20b6b70c91d242b6a2c7b11a9e01d218771cb  Band91LiveP192253.olean
29559d030173d74a07eefe24219c535d3578a9ea4aa4112d15aea8fa1f1bef13  Band91LiveP192253.strict.log
0a8dfba756638e6db083c468ba160ddb4da9fd29c666be2d40431c0e38599f0c  Band91LiveP192253.kernel.log
band91_live_p19_2253 : Strict 13 13 91 ∧ scopeAfterOdd5ShortShift2253 13 13 91 ∧ Cap scopeAfterOdd5ShortShift2253 13 13 91。厳格・監査・独立K合格。BAND91 は W0–19, W22–25, W33–37 の合計29/42窓、終端1/4。今回6窓追加 W17,18,19,25,36,37。残りW20–21、W26–32、W38–41、3終端。W26の部分係数/核等は実carryと区別。実GridSpan/公式cut未完。
中央: 9 paired実供給（空rosterのH0次元、星無しの真のraw、混在原点、実owner、mixed rank、starless wave等）。全Hall/H0の全実条件、全物理行列h0/hRead/GridSpanは未供給。旧K timeoutは再走しない。局所受理を最終成果に数えない。今回の全域H3Exact証明は未完成。
