import ComponentsSI

namespace Shared
open Finset
variable {X C P : Type} [DecidableEq X] [DecidableEq C] [Fintype C]

theorem minimum_cost {D : Type} (a : Finset D) (f : D → ℕ) (ha : a.Nonempty) :
    ∃ u ∈ a, (∀ w ∈ a, f u ≤ f w) ∧ a.card * f u ≤ ∑ w ∈ a, f w := by
  obtain ⟨u,hu,h⟩ := exists_min_image a f ha
  exact ⟨u,hu,h,by simpa using sum_le_sum (s := a) h⟩

local notation "V" => Fintype.card C

theorem ends_min (a : Finset C) (q : Finset P) (c : P → C → C)
    (big : 64 ≤ V) (many : 3*V ≤ 4*a.card)
    (light : ∀ i ∈ q, mass (c i) ≤ 3*V) :
    ∃ u ∈ a, ∃ v ∈ a, u ≠ v ∧
      (∀ w ∈ a, ∑ i ∈ q, size (c i) u ≤ ∑ i ∈ q, size (c i) w) ∧
      (∀ w ∈ a.erase u, ∑ i ∈ q, price (c i) u v ≤ ∑ i ∈ q, price (c i) u w) ∧
      ∑ i ∈ q, price (c i) u v ≤ 24*q.card := by
  obtain ⟨u,hu,h₁,h₂⟩ := minimum_cost a (fun w => ∑ i ∈ q, size (c i) w)
    (card_pos.mp (by omega))
  have avg : ∑ i ∈ q, size (c i) u ≤ 4*q.card := by
    rw [sum_comm] at h₂
    have total : a.card * (∑ i ∈ q, size (c i) u) ≤ q.card * (3*V) :=
      h₂.trans (by simpa using sum_le_sum (s := q) (fun i hi =>
        (sum_le_sum_of_subset (f := size (c i)) (subset_univ a)).trans (light i hi)))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a.card by omega)
    nlinarith [Nat.mul_le_mul_left q.card many]
  have cnt : 2*V ≤ 3*(a.erase u).card := by rw [card_erase_of_mem hu]; omega
  obtain ⟨v,hv,h₃,h₄⟩ := minimum_cost (a.erase u) (fun w => ∑ i ∈ q, price (c i) u w)
    (card_pos.mp (by omega))
  refine ⟨u,hu,v,(mem_erase.mp hv).2,(mem_erase.mp hv).1.symm,h₁,h₃,?_⟩
  rw [sum_comm] at h₄
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (a.erase u).card by omega)
  refine h₄.trans ((sum_le_sum fun i hi =>
    (sum_le_sum_of_subset (f := price (c i) u) (subset_univ (a.erase u))).trans
      (price_total (light i hi))).trans ?_)
  rw [← sum_mul, ← mul_sum]
  nlinarith [Nat.mul_le_mul_right V avg, Nat.mul_le_mul_left q.card cnt]

omit [DecidableEq X] in
theorem available (g : X → C × C) (S : Finset X) (D : ℕ)
    (cap : 8*S.card ≤ V*D) (pos : 0 < D) :
    3*V ≤ 4*#{u | (star g S u).card < D} := by
  have total : (∑ u, (star g S u).card) ≤ S.card*2 := by
    simp only [star,card_filter]
    rw [sum_comm]
    suffices ∀ x ∈ S, (∑ u, if touches (g x) u then 1 else 0 : ℕ) ≤ 2 by
      simpa using sum_le_sum this
    intro x _
    rw [← card_filter]
    have sub : univ.filter (touches (g x)) ⊆ ({(g x).1,(g x).2} : Finset C) := by
      intro u hu; simpa [touches] using (mem_filter.mp hu).2
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  let bad := univ.filter fun u => ¬ (star g S u).card < D
  have h : bad.card*D ≤ S.card*2 := by
    apply le_trans _ ((sum_le_sum_of_subset (f := fun u => (star g S u).card)
      (subset_univ bad)).trans total)
    simpa using sum_le_sum (s := bad) (fun u hu => le_of_not_gt (mem_filter.mp hu).2)
  have hn : 4*bad.card ≤ V := Nat.le_of_mul_le_mul_right (by nlinarith) pos
  have he : #{u | (star g S u).card < D} + bad.card = V :=
    (card_filter_add_card_filter_not (s := univ) _).trans card_univ
  omega

structure Drawing (S : Finset X) (C : Type) [DecidableEq C] (D : ℕ) where
  edge : X → C × C
  distinct : ∀ x ∈ S, (edge x).1 ≠ (edge x).2
  degree : ∀ u, (star edge S u).card ≤ D

variable {S : Finset X} {D : ℕ} {q : Finset P} {answers : P → Finset X}

def Good (q : Finset P) (answers : P → Finset X) (d : Drawing S C D)
    (c : P → C → C) (b : P → ℕ) : Prop :=
  (∀ i ∈ q, b i < V →
    Grows d.edge (S ∩ answers i) (c i) ∧ mass (c i) = V + 2*b i) ∧
  ∑ i ∈ q, b i ≤ 24 * ∑ i ∈ q, (S ∩ answers i).card

theorem build_drawing (big : 64 ≤ V) (cap : 8*S.card ≤ V*D) (pos : 0 < D)
    (q : Finset P) (answers : P → Finset X) :
    ∃ (d : Drawing S C D) (c : P → C → C) (b : P → ℕ), Good q answers d c b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨w,_⟩ := card_pos.mp (show 0 < (univ : Finset C).card by rw [card_univ]; omega)
    refine ⟨⟨fun _ => (w,w),by simp,by simp [star]⟩,fun _ => id,fun _ => 0,?_⟩
    have one (u : C) : univ.filter (fun x => x = u) = {u} := by ext; simp
    simp [Good,Grows,mass,size,one]
  | @insert x S fresh ih =>
    rw [card_insert_of_notMem fresh] at cap
    obtain ⟨d,c,b,live,spent⟩ := ih (by omega)
    let a := univ.filter fun u => (star d.edge S u).card < D
    let part := q.filter fun i => x ∈ answers i ∧ b i < V
    have light : ∀ i ∈ part, mass (c i) ≤ 3*V := by
      intro i hi
      obtain ⟨hq,_,hb⟩ := mem_filter.mp hi
      rw [(live i hq hb).2]; omega
    obtain ⟨u,hu,v,hv,ne,_,_,pay⟩ := ends_min a part c big
      (available _ _ _ (by omega) pos) light
    let g := Function.update d.edge x (u,v)
    have gx : g x = (u,v) := Function.update_self ..
    have eq : ∀ y ∈ S, g y = d.edge y := fun y hy =>
      Function.update_of_ne (by rintro rfl; contradiction) ..
    have diff : ∀ y ∈ insert x S, (g y).1 ≠ (g y).2 := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · rw [gx]; exact ne
      rw [eq y hy]; exact d.distinct _ hy
    have deg : ∀ w, (star g (insert x S) w).card ≤ D := by
      intro w
      have old : star g S w = star d.edge S w :=
        filter_congr fun y hy => by rw [eq y hy]
      rw [star,filter_insert,show S.filter (fun y => touches (g y) w) =
        star d.edge S w from old]
      split
      next hw =>
        have h : w ∈ a := by rw [gx] at hw; rcases hw with rfl | rfl <;> assumption
        exact (card_insert_le _ _).trans (mem_filter.mp h).2
      exact d.degree _
    let c' := fun i => if i ∈ part then join (c i) u v else c i
    let b' := fun i => b i + if i ∈ part then price (c i) u v else 0
    refine ⟨⟨g,diff,deg⟩,c',b',?_,?_⟩
    · intro i hi hb
      have lt : b i < V := lt_of_le_of_lt (Nat.le_add_right ..) hb
      obtain ⟨grow,hm⟩ := live i hi lt
      have old := grow.replace (g' := g) (fun y hy => eq y (mem_inter.mp hy).1)
      by_cases hit : x ∈ answers i
      · have hp : i ∈ part := mem_filter.mpr ⟨hi,hit,lt⟩
        have h : (insert x S ∩ answers i) = insert x (S ∩ answers i) := by
          ext y; simp; grind
        simp only [b',c',hp,↓reduceIte,h] at hb ⊢
        have nc : c i u ≠ c i v := by
          intro bad; simp [price,bad] at hb
        exact ⟨old.insert gx nc, by rw [mass_join nc,hm]; omega⟩
      have hp : i ∉ part := by simp [part,hit]
      have h : (insert x S ∩ answers i) = S ∩ answers i := by ext y; simp; grind
      simpa [c',b',hp,h] using (show Grows g (S ∩ answers i) (c i) ∧
        mass (c i) = V + 2*b i from ⟨old,hm⟩)
    · have delta (i : P) : (insert x S ∩ answers i).card =
          (S ∩ answers i).card + if x ∈ answers i then 1 else 0 := by
        split
        next hit =>
          rw [show (insert x S ∩ answers i) = insert x (S ∩ answers i) by ext; simp; grind,
            card_insert_of_notMem (by simp [fresh])]
        next miss =>
          rw [show (insert x S ∩ answers i) = S ∩ answers i by ext; simp; grind, add_zero]
      have le : part ⊆ q.filter fun i => x ∈ answers i := by
        intro i hi; exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
      have sub : q.filter (· ∈ part) = part := filter_mem_eq_inter.trans
        (inter_eq_right.mpr (filter_subset ..))
      simp only [b',delta,sum_add_distrib,← sum_filter,sub,sum_const,nsmul_one,Nat.cast_id]
      have := card_le_card le
      omega

theorem half (big : 64 ≤ V) (cap : 8*S.card ≤ V*D) (pos : 0 < D)
    (small : ∀ i ∈ q, 64*(S ∩ answers i).card ≤ V) :
    ∃ (d : Drawing S C D) (r : Finset P), r ⊆ q ∧ 2*r.card ≤ q.card ∧
      ∀ i ∈ q, i ∉ r → Forest d.edge (S ∩ answers i) := by
  obtain ⟨d,c,b,live,spent⟩ := build_drawing big cap pos q answers
  let r := q.filter fun i => V ≤ b i
  have sub : r ⊆ q := filter_subset ..
  refine ⟨d,r,sub,?_,fun i hi hn =>
    (live i hi (lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hi,h⟩)))).1.forest⟩
  have debt : r.card * V ≤ ∑ i ∈ q, b i := by
    apply le_trans _ (sum_le_sum_of_subset sub)
    simpa using sum_le_sum (s := r) (fun i hi => (mem_filter.mp hi).2)
  have total : 64 * ∑ i ∈ q, (S ∩ answers i).card ≤ q.card * V := by
    rw [mul_sum]; simpa using sum_le_sum small
  apply Nat.le_of_mul_le_mul_right _ (show 0 < V by omega)
  rw [mul_assoc]
  omega

/-- Each round retires the served pairs. The list need not be
stored by a reader: one successful drawing can be selected in advance. -/
theorem cover (big : 64 ≤ V) (cap : 8*S.card ≤ V*D) (pos : 0 < D)
    (small : ∀ i ∈ q, 64*(S ∩ answers i).card ≤ V)
    (n : ℕ) (hn : q.card < 2^n) :
    ∃ ds : List (Drawing S C D), ds.length ≤ n ∧
      ∀ i ∈ q, ∃ d ∈ ds, Forest d.edge (S ∩ answers i) := by
  induction n generalizing q with
  | zero =>
    have : q = ∅ := card_eq_zero.mp (by rw [pow_zero] at hn; omega)
    exact ⟨[],by simp [this]⟩
  | succ n ih =>
    obtain ⟨d,r,sub,bound,done⟩ := half big cap pos small
    rw [pow_succ] at hn
    obtain ⟨ds,len,all⟩ := ih (q := r) (fun i hi => small i (sub hi)) (by omega)
    refine ⟨d::ds,by simpa,?_⟩
    intro i hi
    by_cases hr : i ∈ r
    · obtain ⟨e,he,h⟩ := all i hr
      exact ⟨e,List.mem_cons_of_mem _ he,h⟩
    exact ⟨d,by simp,done i hi hr⟩

end Shared
