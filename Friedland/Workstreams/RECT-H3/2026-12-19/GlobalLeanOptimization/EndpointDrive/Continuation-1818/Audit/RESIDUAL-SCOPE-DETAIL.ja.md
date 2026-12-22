# 原P37の13葉監査に対する差分

基底 `P := scopeAfterG29D2425660203`、実際の Strict∧P∧Cap、旧58重の祖先条件、元 Coverage.Piece の13葉は `h3-scope-1419/P37-EXACT-13-LEAVES-AE.ja.md` と同じ。元の表を上書きしない。

* `centered` (25≤a≤47, b<4a, L+5≤c, c+6≤2L)：(25,76,157;1166) は原P37で確実に生存。 `centered157_original_p37_live1419` は隔離等定義でStrict3.148s、元P37上で真の独立K4.926s（3,346,600 KiB、2424 first matches）。従って完全な明示点で D：残る実X.2の未供給条件を算術生存のせいにしない。ただし原GridSpanが実際に回収できた場合はAへ移す。
* `smallDeficit` (E≤3b)：BAND候補 (13,13,91;134) は原P37生存、E=35≤39。他のBAND pilot c=95→同一階数射影は不可。Thin Strict+真のP37 K `band91_original_p37_live_1702`。初回腕の物理係数受理はDの一部解消のみ、全対核と42窓が残る。
* `smallWide` (13≤a≤24, 65≤b)：混合G9の (14,117,155;894) は原P37生存（`mixed_g9_point_p37_live1741`）。同じ点の混合Hitおよび一般Validは独立受理済み。Aの具体的非空性あり。ただし原P37に対する累積公式消費と、別条件のP38以後のローカル還元を混同しない。
* `firstAxes`：既存D2(4,27,72;77) witness は受理。真正歴史P37 object+現コンパクトK-only経路と、全て再承認した42772入力を併合しても、真正P38 source は strict OOM（3,633,224 KiB、2.380s）。これだけで原P37の D2 が除外されたことにしない。またP38の失敗を幾何の反例にしない。
* `largeFirst`, `early`, `smallLower`, `smallUpper34`, `smallUpper35`, `outer`, `braid`, `projective`, `upper47`：今回のこのレーンにおける新しい分類変更なし。祖先Scope/Capを保たない一般幾何や点の外部計算で閉じたとは言わない。

これは元P37までの厳密な部分監査と差分であり、13葉の非交差分割や全残量の算出ではない。

**後続の同一ターン更新**：歴史P37＋compactのみの厳格メモリ失敗は、元の狭い第三ギャップ classifier を実消費した別実環境の成功で更新された。原P37ソースが再受理され、原P38 `RectangularH3.Backwards107.official_after_g29_and_d2_both_0203 : H3Exact ↔ Ends scopeAfterG29D2Both0203` は actual narrow レーンで strict/K 受理（object 27095ff062133fc02f82516dcf9de64c1f3fad2a3cb0c8358448297293e99ab3）。これにより D2 (4,27,72;77) は firstAxes/smallDeficit 両方で実公式除外。上記の「strict OOM」は旧環境の診断のみ。ほかの点の P37 独立再生記録は有効だが、新P38の点証拠と同じものではない。`scopeAfterG29D2Both0203 := afterHit P37 fixedD242772Hit0203` なので3点はいずれも固定singletonではなく、各次幅の臨界階数ジャンプでCapを供給できる。新P38点としてのLean受理は別途。

**最新実公式根までの更新**：`official_after_p38_all_wide_g9_1818` (c4a437de…) は元P38を実消費して偶数・奇数・混合の広幅G9を切断。`Band91Centered157SurviveWideG91818` (37524369…) は元P38に続いて、3種類すべての G9 ギャップ条件が両点で不成立であることをLeanで証明した。BANDの唯一候補 t=6 は E=35 に対して t(L−t+1)=114、CENTEREDは t=6,…,12 のいずれも E=734 と一致しない。従って両点はこの根の実残存点で、CENTEREDの除外は非空の切断。

続いて原証明の `Centered.FloorRoster.NewBandPilot.exactGrid_25_76_157_band` の正しい旧本体を復元し、他の同名 `exactGrid` 宣言と混同せずに `official_after_p38_wide_g9_centered157_1818` (32d9038d…) が受理された。これで CENTERED (25,76,157;1166) はD→A→**公式除外**。一方 `band91_live_after_centered157_1818` (0caadd6b…, source 2e68bc1b…) は新しい同じ根への真正Strict/K消費であり、(13,13,91;134) の Scope と Cap を確実に保持。この点は依然Dであり、BANDの物理腕の進捗を公式除外には数えない。証拠は `P38Live`。
