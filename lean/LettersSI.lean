import DrawingSI
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace Shared
open Finset
abbrev Letter := Fin 13
variable {Z L : Type} [DecidableEq Z] [DecidableEq L]

def matchCount (U : Finset Z) (a b : Z → Letter) := #{z ∈ U | a z = b z}

omit [DecidableEq L] in
theorem candidate (S : Finset L) (U : Finset Z) (a : L → Z → Letter) :
    ∃ b, 13^U.card * (∑ i ∈ S, 2^matchCount U b (a i)) ≤ 14^U.card*S.card := by
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [matchCount]⟩
  | @insert z U fresh ih =>
    obtain ⟨b,hb⟩ := ih
    let f : L → ℕ := fun i => 2^matchCount U b (a i)
    let W := fun j => ∑ i ∈ S with a i z = j, f i
    obtain ⟨j,_,_,best⟩ := minimum_cost univ W univ_nonempty
    have cheap : 13 * W j ≤ ∑ i ∈ S, f i := by
      rw [← sum_fiberwise S (fun i => a i z) f]
      simpa [Fintype.card_fin] using best
    let b' := Function.update b z j
    have step (i : L) : 2^matchCount (insert z U) b' (a i) =
        f i + if a i z = j then f i else 0 := by
      have same : U.filter (fun k => b' k = a i k) = U.filter (fun k => b k = a i k) :=
        filter_congr (fun k hk => by
          have d : k ≠ z := by rintro rfl; contradiction
          simp [b',d])
      unfold matchCount
      rw [filter_insert,same,show b' z = j from Function.update_self ..]
      by_cases he : a i z = j
      · simp [he,f,matchCount,fresh,pow_succ,mul_two]
      simp [he,Ne.symm he,f,matchCount]
    refine ⟨b',?_⟩
    simp only [step,sum_add_distrib,← sum_filter,card_insert_of_notMem fresh,pow_succ]
    calc
      _ = 13^U.card * (13*((∑ i ∈ S, f i) + W j)) := by unfold W; ring
      _ ≤ 13^U.card * (14*(∑ i ∈ S, f i)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by unfold f; nlinarith

def overlap (U : Finset Z) (a : L → Z → Letter) (s t : L) :=
  if s = t then 0 else 2^matchCount U (a s) (a t)

theorem candidates (S : Finset L) (U : Finset Z) :
    ∃ a, 13^U.card * (∑ s ∈ S, ∑ t ∈ S, overlap U a s t) ≤ 14^U.card*S.card^2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,by simp⟩
  | @insert s S fresh ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := candidate S U a
    let a' := Function.update a s b
    have same (t : L) (ht : t ∈ S) : a' t = a t :=
      Function.update_of_ne (by rintro rfl; contradiction) ..
    have row : (∑ t ∈ S, overlap U a' s t) = ∑ t ∈ S, 2^matchCount U b (a t) := by
      apply sum_congr rfl
      intro t ht
      rw [overlap,same t ht,show a' s = b from Function.update_self ..,
        ite_eq_right (show s ≠ t by rintro rfl; contradiction)]
    have col : (∑ t ∈ S, overlap U a' t s) = ∑ t ∈ S, overlap U a' s t := by
      apply sum_congr rfl
      intro t _
      simp only [overlap,matchCount,eq_comm]
    have keep : (∑ t ∈ S, ∑ i ∈ S, overlap U a' t i) = ∑ t ∈ S, ∑ i ∈ S, overlap U a t i :=
      sum_congr rfl fun t ht => sum_congr rfl fun i hi => by rw [overlap,overlap,same t ht,same i hi]
    refine ⟨a',?_⟩
    simp only [sum_insert fresh,sum_add_distrib,card_insert_of_notMem fresh]
    rw [show overlap U a' s s = 0 by simp [overlap],keep,col,row]
    nlinarith [Nat.zero_le (14^U.card)]

variable [Fintype L]

/-- The bound concerns every other retained layer, even later ones. -/
theorem layouts (L : Type) [Fintype L] [DecidableEq L] (U : Finset Z) :
    ∃ a : L → Z → Letter, ∀ s, 13^U.card *
      (∑ t ∈ univ.erase s, 2^matchCount U (a s) (a t)) ≤ 4*Fintype.card L*14^U.card := by
  let H := Fintype.card L
  let S := (univ : Finset (L × Bool))
  obtain ⟨a,ha⟩ := candidates S U
  let w := fun s => 13^U.card * ∑ t ∈ S, overlap U a s t
  let good := S.filter fun s => w s ≤ 4*H*14^U.card
  have n : S.card = H*2 := by simp [S,H]
  have enough : H ≤ good.card := by
    by_contra! ht
    have card := card_sdiff_add_card_eq_card (show good ⊆ S from filter_subset ..)
    have large : H < (S \ good).card := by omega
    have lo : (S \ good).card * (4*H*14^U.card) ≤ ∑ i ∈ S, w i := by
      apply le_trans _ (sum_le_sum_of_subset (sdiff_subset : S \ good ⊆ S))
      have le (i : L × Bool) (hi : i ∈ S \ good) : 4*H*14^U.card ≤ w i :=
        le_of_not_ge (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
      simpa using sum_le_sum le
    unfold w at lo
    rw [← mul_sum] at lo
    have pos : 0 < 4*H*14^U.card := Nat.mul_pos (by omega) (by positivity)
    have := Nat.mul_lt_mul_of_pos_right large pos
    rw [n] at ha
    nlinarith
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card L ≤ Fintype.card ↥good by simpa)
  let f := fun s => (e s).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨fun s => a (f s), fun s => ?_⟩
  refine le_trans (Nat.mul_le_mul_left _ ?_) (mem_filter.mp (e s).property).2
  apply le_trans _ (sum_le_sum_of_subset (f := overlap U a (f s))
    (subset_univ ((univ.erase s).image f)))
  rw [sum_image inj.injOn]
  exact sum_le_sum fun t ht => le_of_eq (by rw [overlap,ite_eq_right
    (show f s ≠ f t from fun h => (mem_erase.mp ht).1 (inj h.symm))])

end Shared
