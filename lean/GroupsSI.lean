import AssemblySI

namespace Shared
open Finset
variable {X P : Type} [DecidableEq X] [Fintype P]

omit [DecidableEq X] in
theorem pack (A : P → Finset X) {g b v : ℕ} (pos : 0 < v)
    (room : 256 * (∑ i, (A i).card) ≤ g*b*v) :
    ∃ lists : Fin g → Fin b → Finset X, ∀ i, v ≤ 256*(A i).card →
      ∃ a j, lists a j = A i := by
  let big := univ.filter fun i => v ≤ 256*(A i).card
  have bound : big.card * v ≤ 256 * (∑ i, (A i).card) := by
    apply le_trans _ (Nat.mul_le_mul_left _ (sum_le_sum_of_subset
      (f := fun i => (A i).card) (subset_univ big)))
    rw [mul_sum]
    simpa using sum_le_sum (s := big) (fun i hi => (mem_filter.mp hi).2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥big ≤ Fintype.card (Fin g × Fin b) by
      simpa using Nat.le_of_mul_le_mul_right (bound.trans room) pos)
  let lists := Function.extend e (fun i => A i.val) (fun _ => ∅)
  refine ⟨fun a j => lists (a,j),fun i hi => ?_⟩
  let p : ↥big := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨(e p).1,(e p).2,e.injective.extend_apply _ _ p⟩

namespace Scale
def groups (r k : ℕ) := 2^(206+(r+3-k))
def rounds (d m : ℕ) := 2*(d*12+m)+1
abbrev Stage (r d m : ℕ) :=
  Σ k : Fin (r+4), Fin (groups r k) × Fin (groups r k) × Fin (rounds d m)

def degree (r k : ℕ) := (8*4^r + 4^k - 1) / 4^k

theorem degree_spec {r k : ℕ} (hk : k ≤ r+3) :
    0 < degree r k ∧ 8*4^r ≤ degree r k * 4^k ∧ degree r k * 4^k ≤ 72*4^r := by
  have h := Nat.mod_add_div (8*4^r + 4^k - 1) (4^k)
  have p : 0 < 4^k := by positivity
  have q : 0 < 4^r := by positivity
  have h' := Nat.mod_lt (8*4^r + 4^k - 1) p
  have le := Nat.pow_le_pow_right (n := 4) (by decide) hk
  rw [pow_add] at le
  have b : 8*4^r ≤ degree r k * 4^k ∧ degree r k * 4^k ≤ 72*4^r := by
    unfold degree; rw [mul_comm _ (4^k)]; omega
  exact ⟨Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at b; omega),b⟩

omit [DecidableEq X] in
theorem capacity {r d m k : ℕ} (fit : k ≤ m) (hk : k ≤ r+3)
    (A : P → Finset X) (enough : ∑ i, (A i).card ≤ 2^(d*14+m+r+198)) :
    256 * (∑ i, (A i).card) ≤ groups r k * slots d m k * area d k := by
  apply le_trans (Nat.mul_le_mul_left 256 enough)
  rw [groups,slots,area,show 256 = 2^8 by rfl,show 4 = 2^2 by rfl,← pow_mul,
    ← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scale {r d a : ℕ} (ha : a ≤ 4^d*4^r) :
    ∃ k : Fin (r+4), 64*a ≤ area d k ∧
      (area d k = 4^d ∨ area d k < 256*a) := by
  have ex : ∃ k, 64*a ≤ area d k := by
    refine ⟨r+3,?_⟩
    rw [area,pow_add,pow_add]; nlinarith
  have le : Nat.find ex ≤ r+3 := Nat.find_min' ex (by
    rw [area,pow_add,pow_add]; nlinarith)
  refine ⟨⟨Nat.find ex,by omega⟩,Nat.find_spec ex,?_⟩
  change area d (Nat.find ex) = _ ∨ area d (Nat.find ex) < _
  cases he : Nat.find ex with
  | zero => exact .inl rfl
  | succ k =>
    have small := Nat.find_min ex (show k < Nat.find ex by omega)
    right
    rw [area,← add_assoc,pow_succ]
    unfold area at small
    omega

def eligible (d k : ℕ) (S U W : Finset X) :=
  let a := (S ∩ (U ∩ W)).card
  4^d < U.card ∧ 4^d < W.card ∧ 64*a ≤ area d k ∧
    (area d k = 4^d ∨ area d k < 256*a)

variable {S : Finset X} {r d m : ℕ}

theorem drawings (large : 64 ≤ 4^d) (hS : S.card ≤ 4^d*4^r)
    (k : Fin (r+4)) (left right : Fin (slots d m k) → Finset X) :
    ∃ draw : Fin (rounds d m) → Drawing S (Cell (side d k)) (degree r k),
    ∀ i j, eligible d k S (left i) (right j) →
      ∃ t, Forest (draw t).edge (S ∩ (left i ∩ right j)) := by
  classical
  let q := univ.filter fun p : Cell (slots d m k) => eligible d k S (left p.1) (right p.2)
  let ans := fun p : Cell (slots d m k) => left p.1 ∩ right p.2
  have size : Fintype.card (Cell (side d k)) = area d k := by simp [Cell,area_eq]
  have big : 64 ≤ Fintype.card (Cell (side d k)) := by
    rw [size,area]; exact large.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨pos,lo,_⟩ := degree_spec (r := r) (k := k.val) (by omega)
  have cap : 8 * S.card ≤ Fintype.card (Cell (side d k)) * degree r k := by
    rw [size,area,pow_add]
    exact (Nat.mul_le_mul_left 8 hS).trans (by nlinarith [Nat.mul_le_mul_left (4^d) lo])
  have small : ∀ p ∈ q, 64*(S ∩ ans p).card ≤ Fintype.card (Cell (side d k)) := by
    rw [size]; exact fun p hp => (mem_filter.mp hp).2.2.2.1
  have bound : q.card < 2^rounds d m := by
    apply lt_of_le_of_lt (card_le_univ q)
    rw [Fintype.card_prod,Fintype.card_fin,slots,← pow_add,rounds]
    exact Nat.pow_lt_pow_right (a := 2) (by decide) (by omega)
  obtain ⟨ds,len,h⟩ := cover big cap pos small _ bound
  obtain ⟨fallback,_⟩ := build_drawing big cap pos ∅ ans
  refine ⟨fun t => ds.getD t.val fallback,fun i j he => ?_⟩
  obtain ⟨e,he',ok⟩ := h (i,j) (mem_filter.mpr ⟨mem_univ _,he⟩)
  obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem he'
  exact ⟨⟨t,by omega⟩, by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht] using ok⟩

theorem plan (large : 64 ≤ 4^d) (tail : r+3 ≤ m)
    (hS : S.card ≤ 4^d*4^r) (A : P → Finset X)
    (enough : ∑ i, (A i).card ≤ 2^(d*14+m+r+198)) :
    ∃ p : Stage r d m → Batch S d m,
      (∀ s, (p s).D * 4^(p s).k ≤ 72*4^r) ∧ (∀ s, (p s).k ≤ r+3) ∧
      ∀ i j, 4^d < (A i).card → 4^d < (A j).card →
      ∃ s, ∃ u v : Fin (slots d m (p s).k),
        (p s).left u = A i ∧ (p s).right v = A j ∧
        eligible d (p s).k S (A i) (A j) ∧
        Forest (p s).draw.edge (S ∩ (A i ∩ A j)) := by
  have fits (k : Fin (r+4)) : k.val ≤ m := by omega
  have groups_exist (k : Fin (r+4)) := pack A (by unfold area; positivity)
    (capacity (r := r) (fits k) (by omega) A enough)
  choose group hg using groups_exist
  have jobs (k : Fin (r+4)) (a b : Fin (groups r k)) :=
    drawings large hS k (group k a) (group k b)
  choose draw hd using jobs
  refine ⟨fun ⟨k,a,b,t⟩ =>
    ⟨k,fits k,degree r k,group k a,group k b,draw k a b t⟩,?_,?_,?_⟩
  · rintro ⟨k,a,b,t⟩
    exact (degree_spec (r := r) (k := k.val) (by omega)).2.2
  · rintro ⟨k,a,b,t⟩
    exact Nat.le_of_lt_succ k.isLt
  intro i j hi hj
  let Z := S ∩ (A i ∩ A j)
  have hs : Z.card ≤ S.card := card_le_card inter_subset_left
  obtain ⟨k,lo,sz⟩ := scale (hs.trans hS)
  have zi : Z.card ≤ (A i).card := card_le_card (inter_subset_right.trans inter_subset_left)
  have zj : Z.card ≤ (A j).card := card_le_card (inter_subset_right.trans inter_subset_right)
  obtain ⟨a,u,hu⟩ := hg k i (by omega)
  obtain ⟨b,v,hv⟩ := hg k j (by omega)
  have good : eligible d k S (A i) (A j) := ⟨hi,hj,lo,sz⟩
  obtain ⟨t,ht⟩ := hd k a b u v (by rw [hu,hv]; exact good)
  rw [hu,hv] at ht
  exact ⟨⟨k,a,b,t⟩,u,v,hu,hv,good,ht⟩

end Scale
end Shared
