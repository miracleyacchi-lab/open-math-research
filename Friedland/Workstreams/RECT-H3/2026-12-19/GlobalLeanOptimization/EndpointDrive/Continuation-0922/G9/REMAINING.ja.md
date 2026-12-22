# 一般G9 Step C（0922）

g9_full_owner_native_bin_hlocal0922 は g9_full_owner_actual_local0857 を、Step B の元ラベル G9LiteralBinColumns0857 の Subtype.val と真の g9LiteralMaskedExtra0857 target へ実消費する。入力は g9LiteralBinReceivers0857 recv (recv P) = {P}、各実ownerの割当 ∀ i, group (own i) = P、t≤a,b、r=t+(a−t)*(b−t)。行列rankの追加仮定はない。全配分からこの入力を取り出す作業はStep B側。

g9_pair_hrank_of_physical_tail0922 は同じ g9PairAugment0857 において、全選択armが実ownerに属することから、占有軸に一つでも当たる物理行に文字通り単位列を作る。残りは Function.Surjective (g9PhysicalTailMatrix0922 (g9PairAugment0857 D sel x y group extra l k rev i P Q v z) (g9PhysicalOwnedHead0922 D x y group)).mulVec。ここで占有行はその受信先の実ownerが実際に基底単位座標である場合のみ削る。任意の全枠をcanonicalと仮定していない。特にP/Q同時canonical化を原標点の独立な置換とみなさない。

橋のforward/reverseで反対側tail成分が消えること、および追加divided radialの元スライス支持を確認。extra はそのままであり、対外の未占有行が勝手に消えるとは主張しない。

依然不足：元の対の実配置で両側tail rankを供給すること、他単独の hLocal、全binの実割当とそれらの同時消費。新規無条件領域定理・公式除外は0。

追加受理：g9_join_physical_slices0922 は同一の残余係数行列で二スライスの実全射を結合する。仮定は各選択列が反対側の残余行で零、各対象スライスの実係数行列の全射。局所rankの選択点が異なるままの合成は許さない。
g9_collapse_left_tail_eval0922 / g9_collapse_right_tail_eval0922 は一橋の移動点だけを代入し、元ownerラベルが動かず入力ベクトルの評価が変わらないとき、尾商を成分ごとに保存する。分母を払う式は既受理の元 Tail に限る。

非完全所有者を含む単独スライスの具体的候補：g9_singleton_literal_basis_hlocal0922 が受理された。元ラベル上の基底色 cx/cy と、各元座標対が①実ownerの腕、②選択された元radial、③正しい前後ラベル・向き・係数1をもつ元cross、のいずれかに被覆される入力から、実係数の単位列を構成し元環の hLocal を返す。異なる点で別々にラベルを色付けしてはいない。現行Step Bの各非完全所有者グラフがこの共通色付けを持つとはまだ証明していない。これを一般singleton証人完成とは数えない。

P/Qの完全スロット読戻し g9_collapse_p_payload0922、g9_collapse_q_payload0922 が受理された。片側だけの一般尾補題で止めず、実tagの injectivity により、原ロスターの普通ラベル、所有者、相手owner、保持k、独立速度のすべてについて評価不変を示した。同じ橋のiだけの置換であり、異なる橋を同時にcollapseしない。実P/Qの同一点に必要な全階数遮断多項式、正規化された両側の実残余階数は依然未供給。
