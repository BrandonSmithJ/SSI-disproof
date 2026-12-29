import WindowSI
import RamCharged

namespace Shared
open ThinMatmul WordRAM Filter
open ThinMatmul.PackedRam (rowOrder concatenate concatenate_entry concatenate_length matrix times)

structure Engine where
  source : Supplier
  D : ℕ
  t : ℕ
  C : ℕ
  w : ℕ
  K : ℕ
  base : ℕ

namespace Engine
variable (a : Engine) {B h : ℕ}

def bits (B : ℕ) := measured B B
def cap (B : ℕ) := 2^(a.w * bits B)
def budget (B : ℕ) := a.K*(B*B)

/-- The signed clause alone, with the upstream charge and address bounds.
All choices other than dimensions precede the inputs. -/
def Charged (B h : ℕ) : Prop :=
  let gen := a.source.middle.backend
  Space B (windowRatio 1) a.C (bits B) B B (a.budget B) a.w ∧
  Signed.IntegerRun gen.issue (a.cap B) (bits B) a.C a.D (B^3) a.t B h B 1 (a.budget B) ∧
  gen.Paid (Monic.data_valid (Signed.legal (bits B) h (B^3))) (a.cap B) (bits B)
    a.C a.D a.t B h B a.source.data.bill (32*(B*h+h*B+B*B)) (a.budget B)

def Verified (β : ℝ) := 0 < a.t ∧ a.source.Registered ∧
  ∀ B ≥ a.base, ∀ h : ℕ, 0 < h → (h:ℝ) ≤ (B:ℝ)^β → a.Charged B h

theorem exists_verified {β : ℝ} (lo : 0 ≤ β) (hi : β < 1/2) :
    ∃ a : Engine, a.Verified β := by
  obtain ⟨s,D,t,ht,reg,law⟩ := charged_times (A := 1) (B := 1)
    (by norm_num) (by norm_num) lo (by norm_num; exact hi)
  obtain ⟨_,_,C,w,K,_,run⟩ := law 3 (by norm_num)
  obtain ⟨n,hn⟩ := eventually_atTop.mp run
  refine ⟨⟨s,D,t,C,w,K,n⟩,ht,reg,?_⟩
  intro B hb h pos small
  have e := (hn B hb h pos small).2.2 (B^3) (by norm_num)
  have eq : ⌈(B:ℝ)^(1:ℝ)⌉₊ = B := by simp
  let bill := fun b =>
    s.middle.backend.Paid (Monic.data_valid (Signed.legal (measured B b) h (B^3)))
      (2^(w*measured B b)) (measured B b) C D t b h b s.data.bill
      (32*(b*h+h*b+b*b)) (K*(b*b))
  have paid : bill B := Eq.mp (congrArg bill eq) e.2.2
  have space := e.1
  have correct := e.2.1
  rw [eq] at space correct
  exact ⟨space,correct,paid⟩

def encode {i j : ℕ} (x : Matrix (Fin i) (Fin j) ℕ) (z : Fin i × Fin j) : ℤ :=
  ↑(x z.1 z.2)

def output (F : Matrix (Fin B) (Fin h) ℕ) (G : Matrix (Fin h) (Fin B) ℕ) :=
  Signed.integer a.source.middle.backend.issue (a.cap B) (bits B) a.C a.D (B^3) a.t B h B
    (rowOrder (encode F)) (rowOrder (encode G))

theorem flat (F : Matrix (Fin B) (Fin h) ℕ) (G : Matrix (Fin h) (Fin B) ℕ)
    (paid : a.Charged B h) (hf : ∀ i k, F i k ≤ B^3) (hg : ∀ k j, G k j ≤ B^3) :
    a.output F G = rowOrder (encode (F * G)) := by
  have he := paid.2.1.2 (encode F) (encode G)
    (fun p => by simpa [encode] using hf p.1 p.2)
    (fun p => by simpa [encode] using hg p.1 p.2)
  refine he.trans (congrArg rowOrder ?_)
  funext p
  have all : (List.finRange h).toFinset = Finset.univ := by ext; simp
  rw [matrix,← List.sum_toFinset _ (List.nodup_finRange _),all]
  simp [encode,Matrix.mul_apply,Nat.cast_sum,times]

/-- The conditional is outside the entry accessor: evaluate one product
and take the row-major array view of the result. -/
def view (B : ℕ) (z : List ℤ) (i j : Fin B) :=
  (z.getD (i.val*B+j.val) 0).toNat

def multiply (F : Matrix (Fin B) (Fin h) ℕ) (G : Matrix (Fin h) (Fin B) ℕ) :
    Matrix (Fin B) (Fin B) ℕ :=
  if h = 0 then 0 else Matrix.of (view B (a.output F G))

theorem exact_product (F : Matrix (Fin B) (Fin h) ℕ) (G : Matrix (Fin h) (Fin B) ℕ)
    (paid : 0 < h → a.Charged B h) (hf : ∀ i k, F i k ≤ B^3) (hg : ∀ k j, G k j ≤ B^3) :
    a.multiply F G = F * G := by
  by_cases hz : h = 0
  · subst h; ext; simp [multiply,Matrix.mul_apply]
  rw [multiply,ite_eq_right hz,a.flat F G (paid (by omega)) hf hg]
  ext i j
  let f := fun (i j : Fin B) => encode (F*G) (i,j)
  have lt : i.val*B+j.val < (concatenate f).length := by
    rw [concatenate_length]
    have hi := Nat.mul_le_mul_right B i.isLt
    rw [Nat.succ_mul] at hi
    omega
  change ((concatenate f).getD _ 0).toNat = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,concatenate_entry]
  simp [f,encode]

end Engine
end Shared
