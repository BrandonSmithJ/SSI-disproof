import DrawingSI
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi

namespace Shared
open Finset
variable {X A L : Type} [DecidableEq X] [DecidableEq L] [Fintype L]

abbrev Cell (n : ℕ) := Fin n × Fin n

structure Layer (X A : Type) where
  B : ℕ
  S : Finset X
  D : ℕ
  drawing : Drawing S (Cell B) D
  row : A → Fin B
  col : A → Fin B
  left : A → Finset X
  right : A → Finset X
  key : X → ℕ

namespace Layer
variable (l : Layer X A)

def endpoint (e : X × Bool) : Cell l.B :=
  if e.2 then (l.drawing.edge e.1).1 else (l.drawing.edge e.1).2

def f (e : X × Bool) (i : A) :=
  if l.row i = (l.endpoint e).1 ∧ e.1 ∈ l.left i then l.key e.1 else 0

def g (e : X × Bool) (j : A) : ℕ :=
  if l.col j = (l.endpoint e).2 ∧ e.1 ∈ l.right j then 1 else 0

def ends := l.S ×ˢ (univ : Finset Bool)
def write (i j : A) := ∑ e ∈ l.ends, l.f e i * l.g e j

def common (i j : A) := l.S ∩ (l.left i ∩ l.right j)

theorem entry (i j : A) :
    l.write i j = sums l.drawing.edge l.key (l.common i j) (l.row i,l.col j) := by
  rw [write,ends,sum_product,sums,star,common,← filter_mem_eq_inter,filter_filter,sum_filter]
  apply sum_congr rfl
  intro x hx
  have ne := l.drawing.distinct x hx
  rw [Fintype.sum_bool]
  simp only [f,g,endpoint,↓reduceIte,Bool.false_eq_true,mem_inter,touches]
  grind

variable {b : ℕ} (I J : Fin b → A)

def visible : Finset (Cell l.B) :=
  univ.image fun p : Cell b => (l.row (I p.1),l.col (J p.2))

def restricted := l.ends.filter fun e =>
  ∃ r j, l.f e (I r) ≠ 0 ∧ l.g e (J j) ≠ 0

theorem restrict_entry (r j : Fin b) :
    ∑ e ∈ l.restricted I J, l.f e (I r) * l.g e (J j) = l.write (I r) (J j) := by
  refine sum_filter_of_ne (fun e _ h => ⟨r,j,?_,?_⟩)
  · intro hz; simp [hz] at h
  intro hz; simp [hz] at h

theorem width : (l.restricted I J).card ≤ l.D * (l.visible I J).card := by
  apply card_le_mul_card_image_of_maps_to (f := l.endpoint) _ l.D
  · intro w _
    apply le_trans _ (l.drawing.degree w)
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,b'⟩ h
      obtain ⟨hx,he⟩ := mem_filter.mp h
      have hs := (mem_product.mp (mem_filter.mp hx).1).1
      apply mem_filter.mpr
      exact ⟨hs, by rw [← he]; cases b' <;> simp [endpoint,touches]⟩
    rintro ⟨x,i⟩ hi ⟨y,j⟩ hj eq
    change x = y at eq
    subst y
    have hx := mem_filter.mp hi
    have hy := mem_filter.mp hj
    have e := hx.2.trans hy.2.symm
    have ne := l.drawing.distinct x (mem_product.mp (mem_filter.mp hx.1).1).1
    cases i <;> cases j <;> simp [endpoint] at e ⊢ <;> grind
  intro e he
  obtain ⟨r,j,hf,hg⟩ := (mem_filter.mp he).2
  refine mem_image.mpr ⟨(r,j),mem_univ _,Prod.ext ?_ ?_⟩
  · by_contra hn; simp [f,hn] at hf
  by_contra hn; simp [g,hn] at hg

end Layer

namespace Bank
variable (l : L → Layer X A)
def array (i j : A) := ∑ t, (l t).write i j

structure Window (s : L) where
  I : Fin (l s).B → A
  J : Fin (l s).B → A
  U : Finset X
  W : Finset X
  row : ∀ i, (l s).row (I i) = i
  col : ∀ j, (l s).col (J j) = j
  left : ∀ i, (l s).left (I i) = U
  right : ∀ j, (l s).right (J j) = W

variable {l} {s : L} (w : Window l s)
def terms := (univ.erase s).sigma fun t => (l t).restricted w.I w.J
def h := (terms w).card
noncomputable def term (k : Fin (h w)) := ((terms w).equivFin.symm k).val
noncomputable def F : Matrix (Fin (l s).B) (Fin (h w)) ℕ :=
  Matrix.of fun r k => (l (term w k).1).f (term w k).2 (w.I r)
noncomputable def G : Matrix (Fin (h w)) (Fin (l s).B) ℕ :=
  Matrix.of fun k j => (l (term w k).1).g (term w k).2 (w.J j)

theorem product (r j : Fin (l s).B) :
    (F w * G w) r j = ∑ t ∈ univ.erase s, (l t).write (w.I r) (w.J j) := by
  let value := fun e : Σ _ : L, X × Bool =>
    (l e.1).f e.2 (w.I r) * (l e.1).g e.2 (w.J j)
  rw [Matrix.mul_apply]
  calc
    _ = ∑ e : ↥(terms w), value e.val :=
      Fintype.sum_equiv (terms w).equivFin.symm _ _ (fun _ => rfl)
    _ = ∑ e ∈ terms w, value e := sum_attach _ _
    _ = _ := by
      rw [terms,sum_sigma]
      exact sum_congr rfl (fun t _ => (l t).restrict_entry w.I w.J r j)

def active := (l s).S ∩ (w.U ∩ w.W)

noncomputable def read : Cell (l s).B → ℕ :=
  fun p => array l (w.I p.1) (w.J p.2) - (F w * G w) p.1 p.2

theorem recover : read w = sums (l s).drawing.edge (l s).key (active w) := by
  funext p
  rw [read,product,array,← sum_erase_add _ _ (mem_univ s),Nat.add_sub_cancel_left,
    Layer.entry,Layer.common,w.row,w.col,w.left,w.right]
  rfl

theorem width : h w ≤ ∑ t ∈ univ.erase s,
    (l t).D * ((l t).visible w.I w.J).card := by
  rw [h,terms,card_sigma]
  exact sum_le_sum fun t _ => (l t).width w.I w.J

theorem report {M : ℕ} {back : ℕ → X}
    (keys : ∀ x ∈ (l s).S, leaf M ((l s).key x) ∧ back ((l s).key x) = x)
    (forest : Forest (l s).drawing.edge (active w))
    (q : List (Cell (l s).B)) (all : ∀ u, u ∈ q)
    (n : ℕ) (fuel : q.length + (active w).card ≤ n) :
    ∃ xs, walk (l s).drawing.edge back M n q (read w) = some xs ∧ Reports xs (active w) := by
  rw [recover]
  exact walk_correct forest (fun x hx => (l s).drawing.distinct x (mem_inter.mp hx).1)
    (fun x hx => keys x (mem_inter.mp hx).1) q (fun u _ => all u) n fuel
end Bank
end Shared
