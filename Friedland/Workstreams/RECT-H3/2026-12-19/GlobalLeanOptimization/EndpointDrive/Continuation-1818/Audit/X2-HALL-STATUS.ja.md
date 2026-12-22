# 18:18 中央X.2（元配置・式54読戻し）

凍結: 1741のPureTail/End/Budget/Physical54 と、追加受理のPrimaryRead/SecondaryRead/Correction/FirstAxis。ハッシュ・時間は h3-hall-1741/ACCEPTANCE.tsv。共通原チャートの hG/全受信先 Hall 点は別担当と分離する。

- Row54: r3 は固定22秒 timeout、r4 で U 内の同一スカラー和までは型が付いた。残りは最終テンソルの線形性のみ。r5 は同じ L のまま map_add/sum/smul を全て展開し、その後同一 Q(z) との積を評価する形でキューへ。
- StarKill: 物理星 W′ の原 D* 像がそのまま U_B⊆ker P_B に入ることから、B 方向の η⁻¹ 係数を同じ原 Y と W′ について零とする。W′ 全体を η 倍してしまうと A の必要列も消える。未検証。
- Slopes: 一つの全所有者の傾き衝突ガード。s0 が衝突する元点対だけ既知の因子 η を外すため、共通ガードの eval0 は非零のまま。復元 η≠0 時、真の元傾きの単射性を供給。未検証。
- ShortBOneEta: 元の SecondaryRead のダミー衝突パラメータも η に戻す。具体的な MvPolynomial の変数置換で、物理 δ=ηθρ の同じ3変数へ降ろす。未検証。

最終 h0 は同一原配置・全受信先の Hall と、全受信先の disjoint menu が作る零点ブロック全射を要求。hRead は全列の実 A/B/元 next 補償・普通 first-arm を一つの原物理 L(η,θ,ρ) へ並べ、eval0 d≠0 の共通 d を実際に掛けて R.map(eval t)=eval t d • L(t) を供給する。今回の部品だけではまだこの全行列も無条件 GridSpan/公式除外もない。
RoutineShift は元基本・星を固定し、通常 q のみを相異なる非零整数傾き変位で分離する実候補を作る。元 NativePivotGuard の原傾き s と、復元曲線の η=0 で q だけ共通 anchor に置いた s₀ は別である。H₀ の B 項は最初から anchor を使い、A 項は基本・星しか読まないため、この置換で H₀ の使用成分は変えない。
BlockZero はこの同じ全物理列 R の hDiag（元 local block の零評価）・hOff（他受信先ゼロ）と既合格の局所核ゼロを消費し、元 ordered restore の hker を供給する。Sigma 型の実受信先メニューから blockDiagonal′ を読むため、全局所小行列の一律列挙は不要。hDiag/hOff そのもの・共通 Hall 点は残る。

18:42後の受理: Row54 r5 (厳格4.219秒/3,142,568KiB、独立6.670秒/2,709,884KiB、標準3公理)。同じ原 (54) 補償列を元 P,Q で評価した、A・B・δ/θ 次所有者項の真の等号。既受理 source/olean/log は ACCEPTANCE.tsv。新たに CoreZD を追加: 最大 H₀ 証人の i,j を含む全 g,p 外ラベルの選択済み実 z を同じ SZ の逆で持ち上げる。両原ピボット・原 y を変えず「元 z と物理座標の新しい証人」を構成し、H₀ 証人では (g,p) 初期化が不当に z を置換したと解釈しない。これは未検証。

GuardPayloadOfRetained/Original77GuardPayload の受理と照合した残存型:
- 固定 raw origin と同じ e の上で `hG : Generic Guard`。存在する guard seed だけではなく、原 owner 成分の分母・指定階数・cofactor を同じ非零多項式の積で供給。
- 同じ Guard 上での元基本ラベルの再標識 `hInv`、それを `native_constrained_chart_profile0245` に供給。hInv の別受理インターフェースを異なる raw/pivot に適用してはいけない。
- 各 u で同じ K 個の literal roster における飽和、同じ raw の `f (ownerCounts s)` と物理増分の一致。特に H₀ の実フルランクと各飽和小行列を固定 SY/SZ・固定 e・同じ raw に載せる。共通全受信先の選択のために一受信先の初期化済み z を全受信先の rank 点に流用しない。
- hBudget(75/78) と Rado/End は既受理。新規不変性や抽象 Hall の輪を追加する必要なし。全 receiver 共通の有限非零積の後、原ラベルの同じ R で hDiag/hOff → hker、および同じ M,d,L の実読戻しを一括消費する。
