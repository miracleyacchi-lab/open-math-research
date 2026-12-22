# 長方形H3 継続 2026-12-22 JST 21:59
基準 c844c3509f7a42b4610df136f5203036c10b7b37, P12。第4版・統合稿・V24・既受理原本を固定。H3Exact全域未完成、公式提出/PRなし。
## 今回新規公式cut（親Scope/Capの真の非空証人を含め厳格・独立受理）
- P13: RectangularH3.Backwards107.official_after_below_q_symbolic2159 : H3Exact ↔ Ends scopeAfterBelowQSymbolic2159。hit ∃h m, 2≤h ∧ 2*h+1≤m ∧ m≤2*h*h+2*h ∧ (h−1)*(8*h−1)<5*m ∧ a=4*h+1 ∧ b=2*m ∧ c=2*m+4*h。実P12残存例 (13,20,32;133)。同じ元ラベルの2h幅1ドナー、分割配送・行列和・予算・実物理出口。GridSpan theorem RectangularH3.EarlyTransport46.grid_below_q_symbolic_2159 {h m : ℕ} (hh:2≤h) (hm:2*h+1≤m) (hu:m≤2*h*h+2*h) : GridSpan (4*h+1) (2*m) (2*m+4*h) ((4*h+1)*m+h)。正確rank iff expected_below_q_symbolic_2159。native/fresh object 3bbf9246ab53745dc1dad3165e1861d7f42092f7dc592ddce7547a242bf8d7b4。6773本体、11715付属。delta c57c4ad25f667901e633c9d4027b90e51d1c9f29eeec11efa520f7363037aa76。fresh strict2.910s/3422296 KiB、audit2.353s/3386212。詳細 P13-ACCEPTANCE。
- P14: RectangularH3.Backwards107.official_after_odd6_short_shift2159 : H3Exact ↔ Ends scopeAfterOdd6ShortShift2159。hit ∃m,5≤m ∧ a=6 ∧ b=2*m+1 ∧ c=2*m+6。GridSpan RectangularH3.EarlyTransport46.grid_6_odd_short_shift2159 {m:ℕ}(hm:5≤m): GridSpan 6 (2*m+1) (2*m+6) (6*m+5)。実P13残存例(6,11,16;35)。fresh object 15b624e39853915d14a76a2552fe826c7235c4dd881a2fe47e47a8a1ba4f3ff0、6780/11715。fresh strict3.128s/3424120、audit2.229s/3389464、K2.866s/3071008。delta aec7e98dcfc64642b7ad01abb1d7c1f0d0d29d8b4e31b77f4f410d6c310c72e6。
- P15: RectangularH3.Backwards107.official_after_odd_short_tail2159 : H3Exact ↔ Ends scopeAfterOddShortTail2159。hit ∃h e m, 2≤h ∧ 1≤e ∧ e≤3 ∧ h+1≤m ∧ (h*4+e)*(2*(h*4+e)−3)<(4−e)*(4*m+2*(h*4+e)−1) ∧ a=h*4+e ∧ b=2*m+1 ∧ c=2*m+(h*4+e)。GridSpan RectangularH3.EarlyTransport46.OddShortTail2159.grid_odd_short_tail2159 {h e m : ℕ}(hh:2≤h)(he:1≤e)(hm:h+1≤m): GridSpan (h*4+e) (2*m+1) (2*m+(h*4+e)) ((h*4+e)*m+(3*h+e))。幾何はe≥1全部、実cutはe=1..3のrank gateのみ。元P14非空例(9,17,25;79)。native/fresh 4a66e95c375a6f039b1c6dde19d203d1db07b044df4ecb64c6b44e822f21523c、6791/11715、fresh strict3.310s/3431612、audit2.611s/3396812、K2.989s/3078772。delta c7210fea45411757ec9b36f8f701553cdac99ed35ea6f91d25663ad0b246ab5c。
各rootは親閉包のSHA照合・選択済み推移的headerからの空選択再構成（同じツールチェーン）。別機械でのツールチェーン再取得ではない。最新Scopeの実非空証人以外の個別生存数を推測しない。P13/14/15の新規一般cutは3、全13葉閉鎖は0。
## 算術と省略
RectangularH3.even_t2_rank_gate2159 {a m:ℕ}(ha:7≤a)(hm:7≤m): expected a (2*m) (2*m+a)=a*m+(a+1)/2 ↔ (a%2=0 ∧ (a−2)*(a−1)<4*m) ∨ (a%2=1 ∧ (a−1)*(a−1)<2*m)。厳密・独立受理、P8既cutの判定改善、追加cutではない。
a=9,m≥13の完全純cyclic配送全般の総供給障害はAudit/PURE-TRANSPORT-OBSTRUCTION.ja.md（数学的導出、Lean未形式化）。同じ失敗配置を再探索しない。P7/P8 transpose候補は正確rank gate不成立（監査）。既AllFour/Spare内の重複cutは再走しない。
## BAND / 中央 / 13葉
BAND91 22/42実carry、終端1/4。W15,W16,W35新規paired。W35 fused CActual同じ実35×29の等式がstrict/K、旧分割を省略。他窓・全域hblock/標数0/GridSpanは未完。最新所属確認は別module。
中央詳細は Audit/CENTRAL-2159.ja.md と全型目録。floor/marked label/positive Y/outgoing/zero-send/6 owner ambient/receiver target/topを実消費。j真正H0の全owner同一条件、例外含む全Hall、全物理読戻しhReadは未供給。ReceiverWitness/ReceiverFrameおよびPlainBudgetのK17秒停止はStrict-onlyとして保存し再走しない。H0/full GridSpan/official cut なし。
13葉の正準Scope/Capは Audit/RESIDUAL-13-LATEST.ja.md。上側・外側・PROJECTIVE・CENTERED等は数学的に未閉鎖。全域の空性や提出可能性を主張しない。

## 最終BAND追記
W24も実carry受理。全23/42（W0–16,22–24,33–35）、終端1/4。新規4窓。W24 actual fused C object 0d4aab7479f30411cd46985ad277fc7e1cef4fae4d392aaeca837763c89731a6、strict3.037/2633236 KiB、K9.886/2426264。W24 carry source ff36f80dac34441902633e34ad78a4cb1921789b03ce8da8c8c683fbb05158bc、object a81a6205995f50b89a80ee542bc2279c8ef3242381c25382d46bcc89fe557b53、strict3.663/2633472、K8.993/2329424。W25・36・17は部分供給又は未起動、carryには数えない。残W17–21(5)、W25–32(8)、W36–41(6)、3終端、全域GridSpan/公式cut未完成。根P15でScope/Cap実生存 band91_live_after_odd_tail2159 object381e07f6de9f8353f372f44f975aa397250885830c5e3731321830317cf11809。

## 最終確定 P16
# Odd width / a=4h — parent P15

RectangularH3.EarlyTransport46.OddFourBlock2159.grid_odd_four_blocks2159
  {h m : ℕ} (hh : 2≤h) (hm : h+1≤m) :
  GridSpan (h*4) (2*m+1) (2*m+h*4) ((h*4)*m+3*h)

Strict7.266s/2715840 KiB, audit2.463s/2642880 KiB, K3.655s/2340032 KiB, standard three only. Source SHA58e3a0acc51630744d25fab5fa479cc9767a7b9475a4a8c6993149adb80c93be, object41cfbab8326519e2b536b6b2289e4c750b4b45a36afd81d767a136077f855eed. Real grouped block rosters/allocations, not dense numerical geometry.

RectangularH3.odd_four_rank_gate2159 {h m : ℕ} (hh : 2≤h) :
  expected (h*4) (2*m+1) (2*m+h*4) = (h*4)*m+3*h ↔ (h-1)*(8*h-1)<4*m+2*h
The inequality is strict, and geometry uses the separate lower bound m≥h+1.

RectangularH3.Backwards107.odd_four_164560_live_p15_2159 :
  Strict 16 45 60 ∧ scopeAfterOddShortTail2159 16 45 60 ∧ Cap scopeAfterOddShortTail2159 16 45 60
Object8c18377dd7d5e25cc37b02a08aeca2d3c94eb0644c40d848614e2f961bedfd2b. Exact prior nonempty (16,45,60;364); PureNumericRoster impossible by actual checked aggregate weighted endpoint, not assumed from absence of a search result. This confirms early leaf at P15, not a separate largeFirst-live example.

P16 cut consumes these verified points in OddFourCutP15/OddFourShortShiftCut2159.lean, after the real official_after_odd_short_tail2159. Pending separate native/fresh receipt appended below only if accepted.

RectangularH3.Backwards107.official_after_odd_four_short_shift2159 :
  H3Exact ↔ Ends scopeAfterOddFourShortShift2159

P16 = afterHit P15 oddFourShortShiftHit2159 with the same h,m, strict rank gate and (a,b,c)=(h*4,2*m+1,2*m+h*4). Exact P15 nonempty (16,45,60;364). Native/fresh object identical SHA256 8fab2f402481a8baac2bad81c50b6d4b62e3f0546c9f423d86f3cec4270d819c, source a249f7920abd2e9e3b84eb063aa211b2596236aedbb4d6db5b437b04a47cb5a5. Fresh strict2.628s/3436704 KiB, audit2.466s/3400248 KiB, K4.042s/3081860 KiB. Allowed three axioms only. Exact closure 6800 main/11715 companions, nine new actual paired providers, zero unresolved headers/bare Lean. Graph SHA256 88d2af9a14472c591d600ffcc538f75dd842aa8ebb80ce87fe17c18efcbec674. Delta ../H3-OddFourShortShift-2159-ExactDelta.tar.gz.

BAND91はP16でも実Scope・Cap生存 (band91_live_after_odd_four2159)。23/42 carry、1/4終端。W25のarm56まで個別受理、carry未受理。新規公式cutは4、全13葉の閉鎖は0。中央の全Hall/h0/hRead/無条件出口は未完。公式提出なし。
