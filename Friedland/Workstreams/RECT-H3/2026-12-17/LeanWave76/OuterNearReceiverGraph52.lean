import Mathlib.LinearAlgebra.Prod
/-! constructive one-step receiver path of SECTOR §2.
U × C is the already fixed splitting of the actual middle space
at the current owner U. No quotient map at an earlier vertex is reset. -/
namespace RectangularH3.PaperOuter44.Receiver

variable {F U C W G Q : Type} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup C] [Module F C]
variable [AddCommGroup W] [Module F W] [AddCommGroup G] [Module F G]
variable [AddCommGroup Q] [Module F Q]

/-- The new owner: the intersection W and a shifted complement to U. -/
def graph (e : W →ₗ[F] U) (shift : C →ₗ[F] U) : W × C →ₗ[F] U × C :=
  (e.coprod shift).prod (LinearMap.snd F W C)

@[simp] theorem graph_apply (e : W →ₗ[F] U) (shift : C →ₗ[F] U) (w : W) (c : C) :
    graph e shift (w,c) = (e w + shift c,c) := rfl

theorem graph_injective (e : W →ₗ[F] U) (shift : C →ₗ[F] U)
    (he : Function.Injective e) : Function.Injective (graph e shift) := by
  rintro ⟨w,c⟩ ⟨w',c'⟩ h
  have hc : c=c' := congrArg Prod.snd h
  subst c'
  have hw : e w+shift c=e w'+shift c := congrArg Prod.fst h
  exact Prod.ext (he (add_right_cancel hw)) rfl
/-- The first factor projection is free, in the actual ambient
product, after adding old-owner vectors to the complement. -/
theorem projected_graph (e : W →ₗ[F] U) (β : U →ₗ[F] G)
    (γ T : C →ₗ[F] G) (s : G →ₗ[F] U) (hs : ∀ v, β (s v)=v) :
    (β.coprod γ).comp (graph e (s.comp (T-γ))) = (β.comp e).coprod T := by
  apply LinearMap.ext
  intro z
  rcases z with ⟨w,c⟩
  simp only [LinearMap.comp_apply,LinearMap.coprod_apply,graph_apply,map_add,
    LinearMap.sub_apply,hs,add_assoc,sub_add_cancel]

#print axioms graph_injective
#print axioms projected_graph
end RectangularH3.PaperOuter44.Receiver
