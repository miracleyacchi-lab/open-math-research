# 一般G9 Step B：0922 実割当

## 今回の二相受理（ソースは圧縮封印中）
- g9_take_one_bin0922：順序付き元 donor 列から一つの正確需要を取り、
  内部の唯一の切断残りを carry とし、尾部を元 donor 順序の接尾辞として保持。
- g9_ordered_bins_of_complete_donors0922：独立の各部分集合ではなく、
  単一の元在庫上で総需要を満たす互いに素な全 bin を同時に構成。
  例外 donor は最初の carry として丸ごと入れられる。
- g9_native_stock_complete0922 / disjoint / capacity：
  実元 t-donor の重み w の mark は元順序 t−1−w。
  元ラベルを数値集合に置き換えず、元順序から重みを読み戻す。
- g9_target_of_disjoint_stars0922：互いに素な全割当から元ラベル全体の
  star : Fin R → Option T および target : Fin R → Finset (Fin c) を構成。
  htarget : ∀ i j, j∈target i → star i = some (recv j)。
  共有橋を活性化しない普通星は単独軸。両軸の共有は明示 mask のみ。
- g9_even_total_capacity0922：等式層・元 roster・臨界質量から偶数需要の
  u*(D/2)+ceil(D_s/2) ≤ v*T+T_s を供給。実 stock の合計の証明とは別。
- g9_native_stock_mass0922：元 donor の削除済みラベル集合で、残る実重みと
  削除された k (k<t、0 は無削除) の和は正確に t(t−1)/2。
- g9_odd_paired_split_literal0922：実 bin から重み1の共有予約を一つ抜き、
  残存完全 seed がある場合、相互排反の通常 H/H 標識集合へ分割。
  予約の元ラベルは両方の通常集合に入らない。

## 残る型
まず Step A が供給した literal slot の中心・次数と各 donor の削除 k を
同一視し、その差集合を exact 物理 stock list (特殊 donor、一個の例外 carry を含む) に読む。
偶数では exact stock list から all-bin masked assignment は既存手順で構成可能だが、
この「Step A選択 → 正味 stock」の証明を仮定のまま G9全域を閉じたとはしない。
奇数はさらに同じ ordered run が供給する whole donor の選択（重複なし）、
末混合への先頭未削減 donor、u=2 の s=2 特殊予約、特殊側の元補集合、
各 bin 正確需要と実ledger 統合が必要。
元 hLocal は各 bin の
  ∃ p : G9SameOriginalRaw0412 a b R → ℂ,
    Function.Surjective
      ((g9OriginalRawBlock0453 group (g9LiteralMaskedExtra0857 target)
        l k rev (D t) (sel t)).map (eval p)).mulVec
であり、通常単独と特殊単独の数学的 rank、及び対の hRank が別に残る。
全 hLocal、無条件 GridSpan、公式切断は未完成。

第2封印受理：
RectangularH3.ThirdG9.g9_even_allocation_of_labeled_stock0922 を実施。
正確な原 donor 在庫 disjoint/completeness/capacity、ordinary 総半需要 u·H、
特殊予約の実集合、自己配送が生じない原所有者条件を入力とする。
割当関数 assigned : Fin u → Finset (Fin R)、全 star/target を構成して
各 ordinary 半需要 H、特殊 Hs、各 mask の厳密同値、自己配送なしを返す。
よって受信先ごとの割当・独立した名前の星を新仮定にしていない。
偶数枝のみ、かつ Step A paid star の除去済み実在庫供給は残る。
厳格3.317秒（3,212,204 KiB）・監査2.685秒・独立5.890秒。

奇数補足：g9_take_one_bin_whole0922 は切断前の whole/pivot/tail の元順序分解、
pivot 側の left/carry 差集合、元ラベルの完全保存を返す。この実証跡を使って paired
の2個の非例外 full donor（予約・seed）を選ぶ。単なる総重量は予約の清潔性を保証しない。
