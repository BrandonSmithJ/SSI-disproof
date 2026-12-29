import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

namespace Shared
open Finset
variable {X C : Type} [DecidableEq X] [DecidableEq C]

def touches (e : C × C) (u : C) := u = e.1 ∨ u = e.2
instance (e : C × C) (u : C) : Decidable (touches e u) := by
  unfold touches; infer_instance

def star (g : X → C × C) (A : Finset X) (u : C) :=
  A.filter fun x => touches (g x) u

/-- Hereditary leaf criterion; two parallel edges violate it. -/
def Forest (g : X → C × C) (S : Finset X) :=
  ∀ A ⊆ S, A.Nonempty → ∃ u, (star g A u).card = 1

def sums (g : X → C × C) (key : X → ℕ) (A : Finset X) (u : C) :=
  ∑ x ∈ star g A u, key x

def leaf (M s : ℕ) := M ≤ s ∧ s < 2*M
instance (M s : ℕ) : Decidable (leaf M s) := by unfold leaf; infer_instance

def other (e : C × C) (u : C) := if u = e.1 then e.2 else e.1

def lower (m : C → ℕ) (e : C × C) (k : ℕ) (u : C) :=
  if touches e u then m u - k else m u

/-- The list is the unscanned suffix, with at most one continuation
cell in front. No list of active elements or degrees is an input. -/
def walk (g : X → C × C) (back : ℕ → X) (M : ℕ) :
    ℕ → List C → (C → ℕ) → Option (List X)
  | _, [], _ => some []
  | 0, _::_, _ => none
  | n+1, u::q, m =>
    if leaf M (m u) then
      let x := back (m u)
      (walk g back M n (other (g x) u :: q) (lower m (g x) (m u))).map (x :: ·)
    else walk g back M n q m

variable {g : X → C × C} {key : X → ℕ} {back : ℕ → X} {M : ℕ} {A : Finset X}

omit [DecidableEq X] in
theorem recognize (bound : ∀ x ∈ A, leaf M (key x)) (u : C) :
    leaf M (sums g key A u) ↔ (star g A u).card = 1 := by
  unfold sums
  have h := fun x (hx : x ∈ star g A u) => bound x (mem_filter.mp hx).1
  constructor
  · intro h₁
    have h₂ : (star g A u).card * M ≤ ∑ x ∈ star g A u, key x := by
      simpa using sum_le_sum (s := star g A u) (fun x hx => (h x hx).1)
    have h₃ : (star g A u).card < 2 := by
      by_contra! hn
      exact (not_lt.mpr ((Nat.mul_le_mul_right M hn).trans h₂)) h₁.2
    by_cases he : (star g A u).card = 0
    · rw [card_eq_zero.mp he, sum_empty] at h₁
      unfold leaf at h₁
      omega
    omega
  · intro h₁
    obtain ⟨x,hx⟩ := card_eq_one.mp h₁
    rw [hx, sum_singleton]
    exact h x (by simp [hx])

theorem subtract {x : X} (hx : x ∈ A) :
    lower (sums g key A) (g x) (key x) = sums g key (A.erase x) := by
  funext u
  have h := sum_erase_add A (fun y => if touches (g y) u then key y else 0) hx
  simp only [lower, sums, star, sum_filter, ← h]
  split <;> simp

def Reports (xs : List X) (A : Finset X) := xs.Nodup ∧ xs.toFinset = A

theorem walk_correct (forest : Forest g A)
    (ends : ∀ x ∈ A, (g x).1 ≠ (g x).2)
    (keys : ∀ x ∈ A, leaf M (key x) ∧ back (key x) = x)
    (q : List C) (pending : ∀ v, (star g A v).card = 1 → v ∈ q)
    (n : ℕ) (fuel : q.length + A.card ≤ n) :
    ∃ xs, walk g back M n q (sums g key A) = some xs ∧ Reports xs A := by
  induction n generalizing A q <;> cases q
  case' nil | nil =>
      have he : A = ∅ := by
        by_contra hn
        obtain ⟨u,hu⟩ := forest A (Subset.refl _) (nonempty_iff_ne_empty.mpr hn)
        exact List.not_mem_nil (pending u hu)
      exact ⟨[], by simp [walk], by simp [Reports, he]⟩
  case zero.cons => simp at fuel
  case succ.cons n ih u q =>
      simp only [List.length_cons] at fuel
      have recg := recognize (g := g) (fun x hx => (keys x hx).1) u
      rw [walk]
      split
      next hl =>
        obtain ⟨x,hx⟩ := card_eq_one.mp (recg.mp hl)
        have ⟨mem,hit⟩ := mem_filter.mp (show x ∈ star g A u by simp [hx])
        have val : sums g key A u = key x := by rw [sums, hx, sum_singleton]
        simp only [val, (keys x mem).2, subtract mem]
        have sub := erase_subset x A
        have newq : ∀ v, (star g (A.erase x) v).card = 1 →
            v ∈ other (g x) u :: q := by
          intro v hv
          have eq : star g (A.erase x) v = (star g A v).erase x := by
            ext y; simp [star, and_assoc]
          rw [eq] at hv
          have diff : v ≠ u := by
            rintro rfl
            simp [hx] at hv
          by_cases h : touches (g x) v
          · apply List.mem_cons.mpr; left
            unfold other
            have ne := ends x mem
            unfold touches at hit h
            split <;> grind
          · rw [erase_eq_of_notMem (by simp [star,h])] at hv
            exact List.mem_cons_of_mem _ ((List.mem_cons.mp (pending v hv)).resolve_left diff)
        obtain ⟨xs,hr,hd,ha⟩ := ih (A := A.erase x)
          (fun s hs => forest s (hs.trans sub)) (fun y hy => ends y (sub hy))
          (fun y hy => keys y (sub hy)) _ newq (by
            have := card_pos.mpr (show A.Nonempty from ⟨x,mem⟩)
            rw [List.length_cons, card_erase_of_mem mem]; omega)
        exact ⟨x::xs, by simp [hr], by
          have hh : x ∉ xs := by rw [← List.mem_toFinset, ha]; simp
          simp [Reports, hd, hh, ha, insert_erase mem]⟩
      next hl =>
        refine ih forest ends keys q (fun v hv => ?_) (by omega)
        exact (List.mem_cons.mp (pending v hv)).resolve_left (by
          rintro rfl; exact hl (recg.mpr hv))

end Shared
