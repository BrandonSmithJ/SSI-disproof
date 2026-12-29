import WindowSI
import LettersSI

namespace Shared
open Finset
namespace Bits

abbrev Place (d m : ℕ) := (Fin d × Letter) ⊕ Fin m
abbrev Addr (d m : ℕ) := Place d m → Bool
abbrev Code (d : ℕ) := Bool × Fin d → Letter

structure Axis (d m : ℕ) where
  a : Fin d → Letter
  k : ℕ
  fit : k ≤ m

variable {d m : ℕ}
namespace Axis
variable (s t : Axis d m)

abbrev B := 2^(d+s.k)
abbrev Local := Fin d ⊕ Fin s.k
def pos : s.Local → Place d m
  | .inl i => .inl (i,s.a i)
  | .inr j => .inr (j.castLE s.fit)

theorem inj : Function.Injective s.pos := by
  rintro (i|j) (i'|j') <;> simp [pos,Fin.ext_iff]
  exact fun h _ => h

def Slot := {p : Place d m // p ∉ Set.range s.pos} → Bool

noncomputable instance : Fintype s.Slot := by classical unfold Slot; infer_instance

noncomputable def digits : Fin s.B ≃ (s.Local → Bool) :=
  Fintype.equivOfCardEq (by simp [B,Local])

noncomputable def fields : Addr d m ≃ Fin s.B × s.Slot := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (· ∈ Set.range s.pos) (fun _ => Bool)).trans
    (Equiv.prodCongr (((Equiv.ofInjective _ s.inj).symm.arrowCongr
      (Equiv.refl Bool)).trans s.digits.symm) (Equiv.refl _))

noncomputable def coord (i : Addr d m) := (s.fields i).1
noncomputable def slot (i : Addr d m) := (s.fields i).2
noncomputable def address (u : s.Slot) (r : Fin s.B) := s.fields.symm (r,u)

@[simp] theorem local_address (u : s.Slot) (r : Fin s.B) :
    s.coord (s.address u r) = r := by simp [coord,address]
@[simp] theorem slot_address (u : s.Slot) (r : Fin s.B) :
    s.slot (s.address u r) = u := by simp [slot,address]

theorem project (i : Addr d m) (z : s.Local) :
    s.digits (s.coord i) z = i (s.pos z) := by
  change s.digits (s.digits.symm (fun k => i (s.pos k))) z = _
  rw [Equiv.apply_symm_apply]

theorem slot_count : Fintype.card s.Slot * s.B = 2^(d*13+m) := by
  have h := Fintype.card_congr s.fields
  rw [mul_comm]
  simpa [Addr,Place,Letter] using h.symm

theorem fixed (p : Place d m) (hp : p ∉ Set.range s.pos)
    (i j : Addr d m) (h : s.slot i = s.slot j) : i p = j p :=
  congrFun h ⟨p,hp⟩

theorem visible {n : ℕ} (I : Fin n → Addr d m) (same : ∀ i j, s.slot (I i) = s.slot (I j)) :
    (univ.image fun i => t.coord (I i)).card ≤ 2^matchCount univ s.a t.a * 2^t.k := by
  let U := univ.filter fun i => s.a i = t.a i
  let trace : Fin t.B → ((↥U → Bool) × (Fin t.k → Bool)) :=
    fun r => (fun i => t.digits r (.inl i.val),fun j => t.digits r (.inr j))
  have inj : Set.InjOn trace ↑(univ.image fun i => t.coord (I i)) := by
    intro r hr c hc h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    apply t.digits.injective
    funext z
    cases z with
    | inr l => exact congrFun (congrArg Prod.snd h) l
    | inl l =>
      by_cases eq : s.a l = t.a l
      · exact congrFun (congrArg Prod.fst h) ⟨l,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
      rw [project,project]
      apply s.fixed _ _ _ _ (same i j)
      rintro ⟨k,hk⟩
      cases k <;> simp [pos] at hk
      grind
  have h := card_le_card_of_injOn trace (t := univ) (fun _ _ => mem_univ _) inj
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_coe,U,matchCount] using h
end Axis

def axis (a : Code d) (k : ℕ) (hk : k ≤ m) (b : Bool) : Axis d m :=
  ⟨fun i => a (b,i),k,hk⟩

theorem splitCount (a b : Code d) :
    matchCount univ a b =
      matchCount univ (fun i => a (true,i)) (fun i => b (true,i)) +
      matchCount univ (fun i => a (false,i)) (fun i => b (false,i)) := by
  simp only [matchCount,card_filter,Fintype.sum_prod_type,Fintype.sum_bool]

theorem cells (a b : Code d) {k j : ℕ} (hk : k ≤ m) (hj : j ≤ m)
    {n : ℕ} (I J : Fin n → Addr d m)
    (rows : ∀ r r', (axis a k hk true).slot (I r) = (axis a k hk true).slot (I r'))
    (cols : ∀ c c', (axis a k hk false).slot (J c) = (axis a k hk false).slot (J c')) :
    (univ.image (fun p : Cell n =>
      ((axis b j hj true).coord (I p.1), (axis b j hj false).coord (J p.2)))).card ≤
      2^matchCount univ a b * 4^j := by
  have r := Axis.visible _ (axis b j hj true) I rows
  have c := Axis.visible _ (axis b j hj false) J cols
  refine le_trans (card_le_card (t := (univ.image (fun i => (axis b j hj true).coord (I i))) ×ˢ
    (univ.image fun i => (axis b j hj false).coord (J i))) ?_) ?_
  · intro x hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
  rw [card_product,splitCount,pow_add,show 4^j = 2^j * 2^j by rw [← mul_pow]; rfl]
  refine (Nat.mul_le_mul r c).trans (le_of_eq ?_)
  exact mul_mul_mul_comm _ _ _ _
end Bits
end Shared
