import Elim
import Tensor
import Cards
namespace ResearchVerification.Friedland.SquareH2.RestrictedDirectJet
open SatelliteJetTemplates
open _root_.Friedland.Word
variable {h t j e f p : ℕ}

def delta {l : ℕ} (k : Fin l) (i : Fin l) : ℤ := if k=i then 1 else 0

def packed (d : Data h t j e f p) : Orig h t j e f p → ℕ
  | .inl (s,.inl i) => tensor (delta i) (fun l => Y d s l + dY d s l) (fun l => Z d s l + dZ d s l)
  | .inl (s,.inr (.inl k)) => tensor (X d s) (delta k) (fun l => Z d s l + dZ d s l)
  | .inl (s,.inr (.inr k)) => tensor (X d s) (fun l => Y d s l + dY d s l) (delta k)
  | .inr (.inl k) =>
    tensor (fun i : Fin 3 => if k.val/h/h=i.val then 1 else 0)
      (fun l : Fin (b h j) => if l.val<h ∧ k.val/h%h=l.val then 1 else 0)
      (fun l : Fin (c h j e) => if l.val<h ∧ k.val%h=l.val then 1 else 0)
  | .inr (.inr (s,i)) => tensor (delta i)
      (fun l : Fin (b h j) => get d.py (b h j) s.val l.val)
      (fun l : Fin (c h j e) => get d.pz (c h j e) s.val l.val)

theorem core_eq (k x y z : ℕ) :
    (if k/h/h=x then (1:ℤ) else 0) * (if y<h ∧ k/h%h=y then 1 else 0) *
    (if z<h ∧ k%h=z then 1 else 0) =
    if y<h ∧ z<h ∧ k=x*h*h+y*h+z then 1 else 0 := by
  by_cases hy : y<h
  · by_cases hz : z<h
    · have e : k=x*h*h+y*h+z ↔ k/h/h=x ∧ k/h%h=y ∧ k%h=z := by
        constructor
        · intro he
          have hp : 0<h := by omega
          have h1 : k/h=y+h*x := by
            rw [he,show x*h*h+y*h+z=z+h*(y+h*x) by ring,Nat.add_mul_div_left _ _ hp,
              Nat.div_eq_of_lt hz,zero_add]
          rw [h1,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hy,zero_add,
            Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy,he,
            show x*h*h+y*h+z=z+h*(y+h*x) by ring,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
          simp
        · rintro ⟨rfl,rfl,rfl⟩
          calc
            _ = h*(h*(k/h/h)+k/h%h)+k%h := by rw [Nat.div_add_mod,Nat.div_add_mod]
            _ = _ := by ring
      simp only [hy,hz,true_and,e]
      split_ifs <;> simp_all
    · simp [hz]
  · simp [hy]

theorem packed_entry (d : Data h t j e f p) (u : Orig h t j e f p) (q : Row h j e) :
    (digit (packed d u) (rowCode h j e q).val:K)=(direct d q u:K) := by
  obtain ⟨x,y,z⟩ := q
  change (digit (packed d u) (finProdFinEquiv (x,finProdFinEquiv (y,z))).val:K)=_
  rcases u with ⟨s,i|k|k⟩ | k | ⟨s,i⟩
  · rw [packed,tensor_entry]
    congr 1
    simp only [direct,A,SatelliteJetTemplates.B,D,delta]
    split <;> ring
  · rw [packed,tensor_entry]
    congr 1
    simp only [direct,A,SatelliteJetTemplates.B,D,delta]
    split <;> ring
  · rw [packed,tensor_entry]
    congr 1
    simp only [direct,A,SatelliteJetTemplates.B,D,delta]
    split <;> ring
  · rw [packed,tensor_entry,core_eq]
    simp [direct,A,SatelliteJetTemplates.B,D]
  · rw [packed,tensor_entry]
    congr 1
    simp only [direct,A,SatelliteJetTemplates.B,D,delta]
    split <;> ring

def cached {l : ℕ} (f : Fin l → ℕ) (i : Fin l) : ℕ :=
  ((List.ofFn f)[i.val]?).getD 0

theorem cached_eq {l : ℕ} (f : Fin l → ℕ) (i : Fin l) : cached f i=f i := by
  unfold cached
  rw [List.getElem?_eq_getElem (by simp)]
  simp

def fast (d : Data h t j e f p) : Orig h t j e f p → ℕ
  | .inl (s,.inl i) =>
    cached (fun i : Fin 3 => wide (b h j*c h j e) 3 (nat ∘ delta i)) i *
    (cached (fun s => wide (c h j e) (b h j) (fun l => nat (Y d s l + dY d s l))) s *
     cached (fun s => pack (c h j e) (fun l => nat (Z d s l + dZ d s l))) s)
  | .inl (s,.inr (.inl k)) =>
    cached (fun s => wide (b h j*c h j e) 3 (nat ∘ X d s)) s *
    (cached (fun i => wide (c h j e) (b h j) (nat ∘ delta i)) k *
     cached (fun s => pack (c h j e) (fun l => nat (Z d s l + dZ d s l))) s)
  | .inl (s,.inr (.inr k)) =>
    cached (fun s => wide (b h j*c h j e) 3 (nat ∘ X d s)) s *
    (cached (fun s => wide (c h j e) (b h j) (fun l => nat (Y d s l + dY d s l))) s *
     cached (fun i => pack (c h j e) (nat ∘ delta i)) k)
  | .inr (.inl k) => packed d (.inr (.inl k))
  | .inr (.inr (s,i)) =>
    cached (fun i : Fin 3 => wide (b h j*c h j e) 3 (nat ∘ delta i)) i *
    (cached (fun s : Fin p => wide (c h j e) (b h j) (fun l => nat (get d.py (b h j) s.val l.val))) s *
     cached (fun s : Fin p => pack (c h j e) (fun l => nat (get d.pz (c h j e) s.val l.val))) s)

theorem fast_eq (d : Data h t j e f p) (u : Orig h t j e f p) : fast d u=packed d u := by
  rcases u with ⟨s,i|k|k⟩ | k | ⟨s,i⟩ <;> simp only [fast,cached_eq] <;> rfl

def encoded (d : Data h t j e f p) (sel : Fin (n h j e) → Orig h t j e f p)
    (i : ℕ) : ℕ :=
  if hi : i<n h j e then fold (n h j e) (fast d (sel ⟨i,hi⟩)) else 0

theorem trivial_kernel (d : Data h t j e f p) (sel : Fin (n h j e) → Orig h t j e f p)
    (steps : List Step) (hc : run (n h j e) (encoded d sel) steps [] 0=true)
    (v : Fin (n h j e) → K)
    (hv : ((directMinor d sel).transpose.map (Int.castRingHom K)).mulVec v=0) : v=0 := by
  apply cleared _ _ _ steps hc
  intro i
  unfold encoded
  split
  next hi =>
    rw [fast_eq]
    apply fold_ok
    let a : Fin (n h j e) := ⟨i,hi⟩
    refine Eq.trans ?_ (congrFun hv a)
    refine Finset.sum_congr rfl fun l _ => ?_
    have e' := packed_entry d (sel a) ((rowCode h j e).symm l)
    rw [Equiv.apply_symm_apply] at e'
    exact congrArg (· * v l) e'
  next => exact ok_zero v
end ResearchVerification.Friedland.SquareH2.RestrictedDirectJet
