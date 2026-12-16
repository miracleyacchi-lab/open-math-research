import PacketMultiUniform

/-!
Additional labels with no star assignment still contribute their ordinary
terms in every receiver. We extend only the first-axis control data; the
second and third factors of *all* labels remain variables of the same
simultaneous chart. This permits arbitrary remainders in the label count.
-/
namespace RectangularH3.Packet.Multi.Spare

noncomputable section
variable {m d a r s : ℕ} (ι : Fin s ↪ Fin r)

def push (G : Family m d s) : Family m d r where
  src := ι ∘ G.src
  full j := ι ∘ G.full j
  part := ι ∘ G.part

theorem push_inj (G : Family m d s) (hg : Function.Injective G.all) :
    Function.Injective (push ι G).all := by
  have he : (push ι G).all = ι ∘ G.all := by
    funext i
    rcases i with (u|v)|w <;> rfl
  rw [he]
  exact ι.injective.comp hg

theorem push_covers {G : Fin a → Family m d s} {δ : Fin a → Fin d → Coords a}
    (hc : Covers G δ) : Covers (fun g => push ι (G g)) δ := by
  intro g j
  obtain ⟨h,l,he,hd⟩ := hc g j
  exact ⟨h,l,congrArg (fun F => ι ∘ F) he,hd⟩

theorem push_common {G : Fin a → Family m d s} {δ : Fin a → Fin d → Coords a}
    {t : Fin m → ℂ} {u : ℕ}
    {x f : ListOf s a} {p : Fin s → ℂ} {V : ListOf s a}
    (h : ∀ g, Source (G g) t u x f p V (δ g) (axis g)) :
    ∃ (x' f' : ListOf r a) (p' : Fin r → ℂ) (V' : ListOf r a), ∀ g,
      Source (push ι (G g)) t u x' f' p' V' (δ g) (axis g) := by
  refine ⟨Function.extend ι x 0,Function.extend ι f 0,
          Function.extend ι p 0,Function.extend ι V 0,fun g => ?_⟩
  constructor
  · simpa only [push,Function.comp_apply,ι.injective.extend_apply] using (h g).part
  · simpa only [push,Function.comp_apply,ι.injective.extend_apply] using (h g).src
  · simpa only [push,Function.comp_apply,ι.injective.extend_apply] using (h g).full
  · simpa only [push,Function.comp_apply,ι.injective.extend_apply] using (h g).dest
  · simpa only [push,Function.comp_apply,ι.injective.extend_apply] using (h g).slope
  · simpa only [push,Function.comp_apply,ι.injective.extend_apply] using (h g).motion

/-- Inject the cyclic owners into the labels. The exterior rank count uses
the *actual* r, rather than discarding all r-a*m spare labels. -/
theorem uniform {a b c m k d e n r : ℕ} (ha : d+2≤a) (hr : a*m≤r)
    (hb : b=m+k) (hc : c=m+d*m+e) (hm : 0<m) (hk : 0<k) (he : 0<e) (hn : 0<n)
    (hcap : k+(n-1)≤m) (hfull : d*(k-1)+n≤m) (hs : e≤m ∨ n≤k)
    (hroom : m+d*m+m+(k*e-min (n*m) (k*e))≤r) : GridSpan a b c r := by
  obtain ⟨P⟩ := profile hm hk he hn hcap hs
  let ρ : Fin a × Fin m ≃ Fin (a*m) := finProdFinEquiv
  let ι : Fin (a*m) ↪ Fin r := ⟨Fin.castLE hr,fun _ _ h =>
    Fin.ext (congrArg (fun x : Fin r => x.val) h)⟩
  let E : Fin m ⊕ Fin k ≃ Fin b := finSumFinEquiv.trans (finCongr hb.symm)
  let C : Fin (m+d*m) ⊕ Fin e ≃ Fin c := finSumFinEquiv.trans (finCongr hc.symm)
  obtain ⟨x,f,p,V,hA⟩ := common ha ρ P.t P.L.u
  obtain ⟨x',f',p',V',hA'⟩ := push_common ι hA
  apply global_glue P.L (fun g => push ι (groups ha ρ g)) (dirs ha) x' f' p' V'
      P.inj hA' (push_covers ι (covers ha ρ))
  exact fun g => local_open _ (push_inj ι _ (groups_inj ha ρ g)) E C P hk hfull hroom

end
#print axioms uniform
end RectangularH3.Packet.Multi.Spare
