# 任意部分空間族 Rado の残る有限帰納

次の定理を有限集合の個数で強い帰納法にする。体、空間、原ラベル型、族を個数の帰納仮定の外側で一般化（商への適用で空間が変わるため）。

    (A : I → Submodule k V) (s : Finset I)
    (h : ∀ t ⊆ s, t.card ≤ finrank k (t.sup A)) :
    ∃ v : (i : s) → V, LinearIndependent k v ∧ ∀ i, v i ∈ A i

* 真部分集合 t（空でない）に等号があれば、帰納で t の代表を取り、そのスパン W は t.sup A 以下。独立性から dim W=t.card=dim(t.sup A) なので W=t.sup A。残りラベル u⊆s\t に対し t∪u は disjoint union。保証された rank 不等式を u.card+dim W≤dim(u.sup A⊔W) へ書き直し、商rankを供給する。
* 等号がない場合は任意の1ラベル i∈s から非零の代表を得る（h {i}）。W はその直線で dim W=1。任意の非空 u⊆s.erase i は真部分集合なので u.card+1≤dim(u.sup A)、従って u.card+dim W≤dim(u.sup A⊔W)。空 u は直接。商rankへ同様に輸送。
* 残り族の商、有限集合で帰納、受理済みの lift_and_append_quotient_representatives0113 で組合せる。Sum ラベル型は t⊔(s\t) あるいは {i}⊔(s.erase i) の実互いに素な分割から s の添字に戻し、選んだ元の A への所属を添字ごとに保持する。空集合は LinearIndependent の空族。
* 現在の受理済みは商のdim等式・rank下界・各商代表を本当の A にリフトして左代表を変更せず独立結合する定理。真部分集合の exact dispatch と帰納の一体化を残す。通常の set Hall を代用して得たとは扱わない。
