import WalkSI
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Shared
open Finset
variable {X C : Type} [DecidableEq X] [DecidableEq C]

/-- Component identifiers. Only equality matters. -/
def join (c : C → C) (u v w : C) := if c w = c v then c u else c w

def Grows (g : X → C × C) (S : Finset X) (c : C → C) :=
  (∀ x ∈ S, c (g x).1 = c (g x).2) ∧
  ∀ A ⊆ S, ∀ x ∈ A, ∀ z : C, ∃ w, c w = c (g x).1 ∧ w ≠ z ∧ (star g A w).card = 1

variable {g : X → C × C} {S : Finset X} {c : C → C}

omit [DecidableEq X] in
theorem Grows.forest (h : Grows g S c) : Forest g S := by
  rintro A ha ⟨x,hx⟩
  obtain ⟨w,_,_,hw⟩ := h.2 A ha x hx (g x).1
  exact ⟨w,hw⟩

omit [DecidableEq X] in
theorem Grows.replace (h : Grows g S c) {g' : X → C × C}
    (eq : ∀ x ∈ S, g' x = g x) : Grows g' S c := by
  refine ⟨fun x hx => by rw [eq x hx]; exact h.1 x hx, ?_⟩
  intro A ha x hx z
  obtain ⟨w,hw,d,t⟩ := h.2 A ha x hx z
  have : star g' A w = star g A w := filter_congr (fun y hy => by rw [eq y (ha hy)])
  exact ⟨w, by rw [eq x (ha hx), hw], d, this ▸ t⟩

theorem Grows.insert (h : Grows g S c) {x : X} {u v : C}
    (e : g x = (u,v)) (ne : c u ≠ c v) : Grows g (insert x S) (join c u v) := by
  constructor
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp [join, e, ne]
    · simp [join, h.1 y hy]
  intro A ha y hy z
  have sub : A.erase x ⊆ S := by
    intro b hb
    exact (mem_insert.mp (ha (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
  have keep (w : C) (wu : w ≠ u) (wv : w ≠ v) :
      star g (A.erase x) w = star g A w := by
    ext b
    by_cases hb : b = x
    · rw [hb,star,star,mem_filter,mem_filter,e]; simp [touches,wu,wv]
    simp [star,hb]
  by_cases hx : x ∈ A
  · have side (a : C) (ha' : a = u ∨ a = v) :
        ∃ w, c w = c a ∧ (star g A w).card = 1 := by
      by_cases old : ∃ b ∈ A.erase x, c (g b).1 = c a
      · obtain ⟨b,hb,eq⟩ := old
        obtain ⟨w,hw,wa,t⟩ := h.2 _ sub b hb a
        exact ⟨w,hw.trans eq, by rw [← keep w (by grind) (by grind)]; exact t⟩
      refine ⟨a,rfl,card_eq_one.mpr ⟨x,?_⟩⟩
      ext b
      simp only [star, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hb,hit⟩
        by_contra hn
        have he := mem_erase.mpr ⟨hn,hb⟩
        apply old
        refine ⟨b,he,?_⟩
        rcases hit with rfl | rfl
        · rfl
        exact h.1 b (sub he)
      rintro rfl
      exact ⟨hx,by rw [e]; exact ha'⟩
    by_cases near : c (g y).1 = c u ∨ c (g y).1 = c v
    · obtain ⟨a,ca,la⟩ := side u (.inl rfl)
      obtain ⟨b,cb,lb⟩ := side v (.inr rfl)
      by_cases d : a = z
      · exact ⟨b,by unfold join; grind,by grind,lb⟩
      exact ⟨a,by unfold join; grind,d,la⟩
    have yx : y ≠ x := by rintro rfl; simp [e] at near
    obtain ⟨w,hw,d,t⟩ := h.2 _ sub y (mem_erase.mpr ⟨yx,hy⟩) z
    exact ⟨w,by simp [join,hw],d, by rw [← keep w (by grind) (by grind)]; exact t⟩
  rw [erase_eq_of_notMem hx] at sub
  obtain ⟨w,hw,d,t⟩ := h.2 _ sub y hy z
  exact ⟨w,by simp [join,hw],d,t⟩

variable [Fintype C]

def size (c : C → C) (u : C) := #{w | c w = c u}

def mass (c : C → C) := ∑ u, size c u

def price (c : C → C) (u v : C) :=
  if c u = c v then Fintype.card C else size c u * size c v

omit [DecidableEq X] in
theorem mass_join {u v : C} (d : c u ≠ c v) :
    mass (join c u v) = mass c + 2 * price c u v := by
  have inc (w : C) : size (join c u v) w =
      size c w + (if c w = c u then size c v else 0) +
        (if c w = c v then size c u else 0) := by
    simp only [size,card_filter,← sum_add_distrib,ite_sum_zero]
    apply sum_congr rfl
    intro a _
    unfold join
    grind
  simp only [mass,inc,sum_add_distrib,← sum_filter,sum_const,
    price,ite_eq_right d]
  unfold size
  ring

theorem price_total {u : C} (h : mass c ≤ 3 * Fintype.card C) :
    ∑ v, price c u v ≤ 4 * size c u * Fintype.card C := by
  calc
    _ ≤ ∑ v, ((if c v = c u then Fintype.card C else 0) + size c u * size c v) := by
      apply sum_le_sum
      intro v _
      unfold price; split <;> grind
    _ = size c u * Fintype.card C + size c u * mass c := by
      rw [sum_add_distrib, ← sum_filter,sum_const,← mul_sum]; rfl
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (size c u) h]

end Shared
