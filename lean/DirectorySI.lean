import WalkSI
import Mathlib.Tactic.Linarith

namespace Shared
open Finset
variable {X P : Type} [DecidableEq X] [Fintype P]

/-- Top K by repeated maxima. The proof allows any order for equal counts. -/
theorem top (T : Finset X) (f : X → ℕ) (K : ℕ) :
    ∃ S ⊆ T, S.card ≤ K ∧ ∀ x ∈ T \ S, S.card = K ∧ ∀ y ∈ S, f x ≤ f y := by
  induction K with
  | zero => exact ⟨∅,by simp⟩
  | succ K ih =>
    obtain ⟨S,sub,sz,best⟩ := ih
    by_cases full : (T \ S).Nonempty
    · obtain ⟨y,hy,hm⟩ := exists_max_image _ f full
      obtain ⟨mem,fresh⟩ := mem_sdiff.mp hy
      have he : (insert y S).card = K+1 := by rw [card_insert_of_notMem fresh,(best y hy).1]
      refine ⟨insert y S,insert_subset mem sub,he.le,?_⟩
      intro x hx
      have h : x ∈ T \ S := mem_sdiff.mpr
        ⟨(mem_sdiff.mp hx).1,fun hs => (mem_sdiff.mp hx).2 (mem_insert_of_mem hs)⟩
      refine ⟨he,fun z hz => ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact hm x h
      exact (best x h).2 z hz
    exact ⟨S,sub,by omega,fun x hx => (full ⟨x,hx⟩).elim⟩

def N (A : P → Finset X) := ∑ i, (A i).card
def names (A : P → Finset X) := univ.biUnion A
def freq (A : P → Finset X) (x : X) := #{i | x ∈ A i}
def kept (A : P → Finset X) (S : Finset X) (i : P) := A i ∩ S
def rare (A : P → Finset X) (S : Finset X) (i j : P) := (A i ∩ A j) \ S
def entries (A : P → Finset X) (S : Finset X) := ∑ i, ∑ j, (rare A S i j).card

theorem frequencies (A : P → Finset X) : ∑ x ∈ names A, freq A x = N A := by
  simp only [freq,card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr]
  exact fun x hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

theorem rare_count (A : P → Finset X) (S : Finset X) :
    entries A S = ∑ x ∈ names A \ S, freq A x * freq A x := by
  have eq (i j : P) : rare A S i j = (names A \ S).filter fun x => x ∈ A i ∧ x ∈ A j := by
    ext x
    simp only [rare,mem_sdiff,mem_inter,mem_filter]
    have h : x ∈ A i → x ∈ names A := fun hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
    grind
  simp only [entries,eq,card_filter]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [freq,card_filter,sum_mul,mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  split_ifs <;> simp_all

theorem choose_kept (A : P → Finset X) (K : ℕ) :
    ∃ S ⊆ names A, S.card ≤ K ∧ K * entries A S ≤ N A ^ 2 ∧
      ∀ x ∈ names A \ S, ∀ y ∈ S, freq A x ≤ freq A y := by
  obtain ⟨S,sub,bound,h⟩ := top (names A) (freq A) K
  refine ⟨S,sub,bound,?_,fun x hx => (h x hx).2⟩
  have lo (x : X) (hx : x ∈ names A \ S) : K * freq A x ≤ N A := by
    rw [← frequencies,← (h x hx).1]
    apply le_trans _ (sum_le_sum_of_subset sub)
    simpa using sum_le_sum (h x hx).2
  rw [rare_count,mul_sum,pow_two]
  refine le_trans (b := N A * ∑ x ∈ names A \ S, freq A x) ?_ ?_
  · rw [mul_sum]
    exact sum_le_sum (fun x hx => by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (lo x hx))
  exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset sdiff_subset).trans (frequencies A).le)

theorem kept_le (A : P → Finset X) (S : Finset X) : N (kept A S) ≤ N A :=
  sum_le_sum fun _ _ => card_le_card inter_subset_left

omit [DecidableEq X] in
theorem long_count (A : P → Finset X) (T : ℕ) :
    #{i | T < (A i).card} * T ≤ N A := by
  apply le_trans _ (sum_le_sum_of_subset (f := fun i => (A i).card)
    (subset_univ (univ.filter fun i => T < (A i).card)))
  simpa using sum_le_sum (s := univ.filter fun i => T < (A i).card)
    (fun i hi => (mem_filter.mp hi).2.le)

noncomputable def scan (U W : Finset X) := U.toList.filter fun x => x ∈ W

theorem scan_ok (U W : Finset X) : Reports (scan U W) (U ∩ W) := by
  refine ⟨U.nodup_toList.filter _,?_⟩
  simp [scan,filter_mem_eq_inter]

omit [Fintype P] in
theorem combine (A : P → Finset X) (S : Finset X) (i j : P) {xs : List X}
    (h : Reports xs (kept A S i ∩ kept A S j)) :
    Reports ((rare A S i j).toList ++ xs) (A i ∩ A j) := by
  constructor
  · refine List.nodup_append.mpr ⟨nodup_toList _,h.1,?_⟩
    rintro a ha b hb rfl
    rw [← List.mem_toFinset,h.2] at hb
    exact (mem_sdiff.mp (mem_toList.mp ha)).2 (mem_inter.mp (mem_inter.mp hb).1).2
  rw [List.toFinset_append,toList_toFinset,h.2]
  ext x; simp [rare,kept]; grind

end Shared
