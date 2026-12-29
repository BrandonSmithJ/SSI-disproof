import BitsSI

namespace Shared
open Finset Bits
variable {X L : Type} [DecidableEq X] [DecidableEq L] [Fintype L]
  {d m : ℕ} {S : Finset X}

/-- Slots are numbered before choosing the two address permutations. -/
def slots (d m k : ℕ) := 2^(d*12+(m-k))
def side (d k : ℕ) := 2^(d+k)
def area (d k : ℕ) := 4^(d+k)

theorem area_eq (d k : ℕ) : side d k * side d k = area d k := by
  unfold side area; rw [← mul_pow]; rfl

noncomputable def number (s : Axis d m) : s.Slot ≃ Fin (slots d m s.k) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < s.B by unfold Axis.B; positivity)
    rw [s.slot_count,slots,Axis.B,← pow_add]
    have := s.fit
    congr 1; omega)

structure Batch (S : Finset X) (d m : ℕ) where
  k : ℕ
  fit : k ≤ m
  D : ℕ
  left : Fin (slots d m k) → Finset X
  right : Fin (slots d m k) → Finset X
  draw : Drawing S (Cell (side d k)) D

namespace Batch
variable (p : Batch S d m) (a : Code d)
noncomputable def layer (key : X → ℕ) : Layer X (Addr d m) where
  B := side d p.k
  S := S
  D := p.D
  drawing := p.draw
  row := (axis a p.k p.fit true).coord
  col := (axis a p.k p.fit false).coord
  left i := p.left (number _ ((axis a p.k p.fit true).slot i))
  right j := p.right (number _ ((axis a p.k p.fit false).slot j))
  key := key

noncomputable def vec (b : Bool) (i : Fin (slots d m p.k)) :=
  let ax := axis a p.k p.fit b
  ax.address ((number ax).symm i)

variable (plan : L → Batch S d m) (codes : L → Code d) (keys : L → X → ℕ)
noncomputable def bank (s : L) := (plan s).layer (codes s) (keys s)

variable (s : L) (i j : Fin (slots d m (plan s).k))
noncomputable def window : Bank.Window (bank plan codes keys) s where
  I := (plan s).vec (codes s) true i
  J := (plan s).vec (codes s) false j
  U := (plan s).left i
  W := (plan s).right j
  row r := Axis.local_address (axis (codes s) _ (plan s).fit true) _ r
  col c := Axis.local_address (axis (codes s) _ (plan s).fit false) _ c
  left r := by
    let ax := axis (codes s) _ (plan s).fit true
    exact congrArg (plan s).left ((congrArg (number ax)
      (ax.slot_address ((number ax).symm i) r)).trans ((number ax).apply_symm_apply _))
  right c := by
    let ax := axis (codes s) _ (plan s).fit false
    exact congrArg (plan s).right ((congrArg (number ax)
      (ax.slot_address ((number ax).symm j) c)).trans ((number ax).apply_symm_apply _))

theorem thin {R : ℕ} (degree : ∀ t, (plan t).D * 4^(plan t).k ≤ 72*R)
    (layout : 13^(2*d) * (∑ t ∈ univ.erase s,
      2^matchCount univ (codes s) (codes t)) ≤ 4*Fintype.card L*14^(2*d)) :
    13^(2*d) * Bank.h (window plan codes keys s i j) ≤ 288*R*Fintype.card L*14^(2*d) := by
  let w := window plan codes keys s i j
  have bound : Bank.h w ≤ 72*R * (∑ t ∈ univ.erase s,
      2^matchCount univ (codes s) (codes t)) := by
    rw [mul_sum]
    refine (Bank.width w).trans (sum_le_sum fun t _ => ?_)
    have seen := cells (codes s) (codes t) (plan s).fit (plan t).fit w.I w.J
      (fun r r' => (Axis.slot_address (axis (codes s) _ (plan s).fit true) _ r).trans
        (Axis.slot_address (axis (codes s) _ (plan s).fit true) _ r').symm)
      (fun c c' => (Axis.slot_address (axis (codes s) _ (plan s).fit false) _ c).trans
        (Axis.slot_address (axis (codes s) _ (plan s).fit false) _ c').symm)
    refine (Nat.mul_le_mul_left (plan t).D seen).trans ?_
    rw [mul_comm (2^matchCount ..),← mul_assoc]
    exact Nat.mul_le_mul_right _ (degree t)
  exact (Nat.mul_le_mul_left _ bound).trans (by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ layout).trans (le_of_eq (by ring)))

end Batch

namespace Labels
variable (L : Type) [Fintype L] (S : Finset X)
abbrev count := Fintype.card L * S.card
noncomputable def enum : L × ↥S ≃ Fin (count L S) :=
  Fintype.equivOfCardEq (by simp [count])

noncomputable def key (s : L) (x : X) :=
  if hx : x ∈ S then count L S + (enum L S (s,⟨x,hx⟩)).val else 0

noncomputable def back [Inhabited X] (n : ℕ) : X :=
  if h : n-count L S < count L S then ((enum L S).symm ⟨_,h⟩).2.val else default

theorem valid [Inhabited X] (s : L) (x : X) (hx : x ∈ S) :
    leaf (count L S) (key L S s x) ∧ back L S (key L S s x) = x := by
  rw [key,dite_eq_left hx]
  generalize he : enum L S (s,⟨x,hx⟩) = i
  refine ⟨by unfold leaf; omega,?_⟩
  rw [back,Nat.add_sub_cancel_left,dite_eq_left i.isLt]
  change ((enum L S).symm i).2.val = x
  rw [← he,Equiv.symm_apply_apply]

theorem bounded (s : L) (x : X) : key L S s x ≤ 2*count L S := by
  unfold key; split <;> omega

end Labels

namespace Bank
variable {A : Type} {l : L → Layer X A} {s : L}
theorem factor_bounds (w : Window l s) {M : ℕ}
    (small : ∀ t x, (l t).key x ≤ M) :
    (∀ i k, F w i k ≤ M) ∧ (∀ k j, G w k j ≤ 1) := by
  constructor
  · intro i k
    simp only [F,Matrix.of_apply,Layer.f]; split
    · exact small _ _
    omega
  intro k j
  simp only [G,Matrix.of_apply,Layer.g]; split <;> omega

omit [DecidableEq L] in
theorem array_bound {M : ℕ} (small : ∀ t x, (l t).key x ≤ 2*M)
    (total : ∑ t, (l t).S.card ≤ M) (i j : A) : array l i j ≤ 2*M^2 := by
  calc
    _ ≤ ∑ t, (l t).S.card * (2*M) := by
      apply sum_le_sum; intro t _
      rw [Layer.entry,sums]
      refine le_trans (sum_le_sum_of_subset (f := (l t).key)
        (show star _ ((l t).common i j) _ ⊆ (l t).S from
          (filter_subset ..).trans inter_subset_left)) ?_
      simpa using sum_le_sum (s := (l t).S) (fun x _ => small t x)
    _ ≤ _ := by rw [← sum_mul]; nlinarith
end Bank
end Shared
