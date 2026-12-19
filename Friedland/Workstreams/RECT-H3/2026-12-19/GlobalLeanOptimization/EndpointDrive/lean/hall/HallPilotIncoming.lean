import HallPilotOwners
open scoped BigOperators
namespace RectangularH3.Packet.HallPilot
set_option maxRecDepth 15000
set_option maxHeartbeats 22000000
def incoming (g : Fin 25) : List (Fin 334) := (#[[26,27,28,29,120,121,122,123,124,125,126,127,128,129,130,200,201,202,203,204],[40,41,42,43,44,45,213,214,215,216,217,218,219,240,241,242,243,244,245,246,247,248,249],[187,188],[13,14,15,16,53,54,55,106,107,108,109,110,111,112,113],[280,281,282,283,284,285,286,307,308,309,310,311,312,313,314,315,316,320,321,322],[267,268],[46,47,133,134,135,136,137,138,139,140,141,142,293,294,295,296],[0,1,2,3,4,5,56,57,58,66,67,68,69,70,71,72,73,74,75,76,77,78,79],[227,228],[80,81,82,83,84,205,206,207,208,209,210,211,212,297,298,299,300],[85,86,87,88,89,90,253,254,255,256,257,258,323,324,325,326,327,328,329,330,331,332,333],[250,251,252],[114,115,116,117,118,119,229,230,259,260,261,262,263,264,265,266],[91,92],[143,144,145,146,147,148,149,150,151,152,231,232,233,234,235,236,237,238,239],[17,18,19,20,21,22,30,31,32,33,34,35,36,37,38,39,93,94,95,96],[269,270],[189,190,191,192,193,194,195,196,197,198,199,301,302,303,304,305,306,317,318,319],[173,174,175,176,177,178,179,180,181,182,183,184,185,186,287,288,289,290,291,292],[271,272,273,274,275,276,277,278,279],[6,7,8,9,10,11,12,153,154,155,156,157,158,159,220,221,222,223],[23,24,25,59,60,61,62,63,64,65,160,161,162,163,164,165,166,167,168,169],[131,132],[48,49,50,51,52,97,98,99,100,101,102,103,104,105,224,225,226],[170,171,172]] : Array (List (Fin 334)))[g.val]!
def m (g : Fin 25) : ℕ := (incoming g).length
def arr (g : Fin 25) (v : Fin (m g)) : Fin 334 := (incoming g).get v
theorem incoming_all_color : ∀ g : Fin 25, (incoming g).all (fun l => color l == g) = true := by
  decide +kernel
theorem incoming_nodup : ∀ g : Fin 25, (incoming g).Nodup := by decide +kernel
theorem arr_color (g : Fin 25) (v : Fin (m g)) : color (arr g v)=g := by
  exact beq_iff_eq.mp (List.all_eq_true.mp (incoming_all_color g) _ (List.get_mem _ v))
theorem arr_inj (g : Fin 25) : Function.Injective (arr g) := by
  intro a b h
  exact (incoming_nodup g).get_inj_iff.mp h

def packedArr (w : Σ g : Fin 25, Fin (m g)) : Fin 334 := arr w.1 w.2
theorem packedArr_inj : Function.Injective packedArr := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  change arr i a=arr j b at h
  have he : i=j := (arr_color i a).symm.trans ((congrArg color h).trans (arr_color j b))
  subst j
  exact congrArg (Sigma.mk i) (arr_inj i h)
theorem packedArr_surj : Function.Surjective packedArr := by
  have hc : Fintype.card (Σ g : Fin 25, Fin (m g)) = Fintype.card (Fin 334) := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    decide +kernel
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨packedArr_inj,hc⟩).2

theorem arr_hit (g : Fin 25) (l : Fin 334) (h : color l=g) : ∃ v, arr g v=l := by
  obtain ⟨⟨i,v⟩,hv⟩ := packedArr_surj l
  change arr i v=l at hv
  have hi : i=g := (arr_color i v).symm.trans ((congrArg color hv).trans h)
  subst i
  exact ⟨v,hv⟩

#print axioms arr_hit
#print axioms arr_inj
end RectangularH3.Packet.HallPilot
