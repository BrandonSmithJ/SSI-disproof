import GroupsSI
import DirectorySI

namespace Shared
open Finset Bits
variable {X A L P : Type} [DecidableEq X] [Fintype P] [DecidableEq L] [Fintype L]

/-- A query can only access the shared arrays, pointers, factors and
directories below. In particular it cannot assemble a fresh drawing. -/
structure Tables (X A L : Type) where
  square : A → A → ℕ
  M : ℕ
  back : ℕ → X
  B : L → ℕ
  slots : L → ℕ
  edge : (s : L) → X → Cell (B s) × Cell (B s)
  vec : (s : L) → Bool → Fin (slots s) → Fin (B s) → A

structure Ticket (t : Tables X A L) where
  s : L
  i : Fin (t.slots s)
  j : Fin (t.slots s)
  h : ℕ
  F : Matrix (Fin (t.B s)) (Fin h) ℕ
  G : Matrix (Fin h) (Fin (t.B s)) ℕ

abbrev Multiply := ∀ {B h : ℕ}, Matrix (Fin B) (Fin h) ℕ →
  Matrix (Fin h) (Fin B) ℕ → Matrix (Fin B) (Fin B) ℕ

namespace Ticket
variable {t : Tables X A L} (z : Ticket t)
abbrev B := t.B z.s
def Matches (mul : Multiply) := mul z.F z.G = z.F * z.G

noncomputable def result (mul : Multiply) :=
  let correction := mul z.F z.G
  let values := fun p : Cell z.B =>
    t.square (t.vec z.s true z.i p.1) (t.vec z.s false z.j p.2) - correction p.1 p.2
  walk (t.edge z.s) t.back t.M (2*(z.B*z.B)) univ.toList values

def Sound (d R H : ℕ) (Y : Finset X) :=
  2^d ≤ z.B ∧ z.B*z.B ≤ 4^d + 256*Y.card ∧
  13^(2*d)*z.h ≤ 288*R*H*14^(2*d) ∧
  (∀ i k, z.F i k ≤ 2*t.M) ∧ (∀ k j, z.G k j ≤ 1) ∧
  ∀ mul : Multiply, z.Matches mul → ∃ xs, z.result mul = some xs ∧ Reports xs Y
end Ticket

namespace Batch
variable {d m : ℕ} {S : Finset X} [Inhabited X]
variable (plan : L → Batch S d m) (codes : L → Code d)

noncomputable def store : Tables X (Addr d m) L where
  square := Bank.array (bank plan codes (Labels.key L S))
  M := Labels.count L S
  back := Labels.back L S
  B s := side d (plan s).k
  slots s := slots d m (plan s).k
  edge s := (plan s).draw.edge
  vec s := (plan s).vec (codes s)

theorem ticket {R : ℕ} (degree : ∀ t, (plan t).D * 4^(plan t).k ≤ 72*R)
    (layout : ∀ s, 13^(2*d) * (∑ t ∈ univ.erase s,
      2^matchCount univ (codes s) (codes t)) ≤ 4*Fintype.card L*14^(2*d))
    {s : L} {i j : Fin (slots d m (plan s).k)} {Y : Finset X}
    (eq : S ∩ ((plan s).left i ∩ (plan s).right j) = Y)
    (lo : 64*Y.card ≤ area d (plan s).k)
    (hi : area d (plan s).k ≤ 4^d + 256*Y.card)
    (forest : Forest (plan s).draw.edge Y) :
    ∃ z : Ticket (store plan codes), z.Sound d R (Fintype.card L) Y := by
  let w := window plan codes (Labels.key L S) s i j
  let z : Ticket (store plan codes) := ⟨s,i,j,Bank.h w,Bank.F w,Bank.G w⟩
  have size : z.B*z.B = area d (plan s).k := area_eq d _
  obtain ⟨hf,hg⟩ := Bank.factor_bounds w (Labels.bounded L S)
  refine ⟨z,Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ (plan s).k),
    size.le.trans hi,thin plan codes _ s i j degree (layout s),hf,hg,?_⟩
  intro mul ok
  simp only [Ticket.result,show mul z.F z.G = z.F * z.G from ok]
  have active : Bank.active w = Y := eq
  rw [← active] at forest ⊢
  apply Bank.report w (Labels.valid L S s) forest _ (fun v => mem_toList.mpr (mem_univ v))
  rw [length_toList,card_univ,Fintype.card_prod,Fintype.card_fin,active]
  change z.B*z.B + Y.card ≤ 2*(z.B*z.B)
  omega

end Batch

structure Index (X A L P : Type) where
  shared : Tables X A L
  U : P → Finset X
  rareList : P → P → List X
  record : P → P → Option (Ticket shared)
  T : ℕ

namespace Index
variable (I : Index X A L P)

noncomputable def query (mul : Multiply) (i j : P) : Option (List X) :=
  let short := if (I.U i).card ≤ (I.U j).card then scan (I.U i) (I.U j)
    else scan (I.U j) (I.U i)
  let xs := if min (I.U i).card (I.U j).card ≤ I.T then some short
    else (I.record i j).bind (fun z => z.result mul)
  xs.map (I.rareList i j ++ ·)

def Correct (F : P → Finset X) (mul : Multiply) :=
  ∀ i j, ∃ xs, I.query mul i j = some xs ∧ Reports xs (F i ∩ F j)

def Certified (F : P → Finset X) (S : Finset X) (d R : ℕ) :=
  I.T = 4^d ∧ I.U = kept F S ∧ I.rareList = (fun i j => (rare F S i j).toList) ∧
  I.shared.M = Fintype.card L*S.card ∧
  (∀ i j, I.shared.square i j ≤ 2*I.shared.M^2) ∧
  ∀ i j, if min (I.U i).card (I.U j).card ≤ I.T then I.record i j = none
    else ∃ z, I.record i j = some z ∧ z.Sound d R (Fintype.card L) (I.U i ∩ I.U j)

omit [Fintype P] [DecidableEq L] in
theorem query_correct {F : P → Finset X} {S : Finset X} {d R : ℕ}
    (h : I.Certified F S d R) (mul : Multiply)
    (ok : ∀ i j z, I.record i j = some z → z.Matches mul) : I.Correct F mul := by
  obtain ⟨_,u,v,_,_,rec⟩ := h
  intro i j
  specialize rec i j
  rw [query,v]
  by_cases short : min (I.U i).card (I.U j).card ≤ I.T
  · simp only [short,↓reduceIte,Option.map_some]
    refine ⟨_,rfl,combine F S i j ?_⟩
    rw [← u]
    split
    · exact scan_ok _ _
    rw [inter_comm]; exact scan_ok _ _
  rw [ite_eq_right short] at rec
  obtain ⟨z,hit,_,_,_,_,_,law⟩ := rec
  obtain ⟨xs,out,good⟩ := law mul (ok i j z hit)
  rw [u] at good
  exact ⟨_,by simp [short,hit,out],combine F S i j good⟩
end Index

namespace Scale
open Batch
variable [Inhabited X]

abbrev System (r d m : ℕ) (X P : Type) := Index X (Addr d m) (Stage r d m) P

theorem reduction {r d m : ℕ} (large : 64 ≤ 4^d) (tail : r+3 ≤ m)
    (F : P → Finset X) (input : N F ≤ 2^(d*14+m+r+198)) :
    ∃ S ⊆ names F, S.card ≤ 4^d*4^r ∧ (4^d*4^r) * entries F S ≤ N F ^ 2 ∧
      ∃ I : System r d m X P, I.Certified F S d (4^r) ∧
        ∀ s, I.shared.slots s * I.shared.B s = 2^(d*13+m) ∧
          I.shared.B s ≤ 2^(d+r+3) := by
  classical
  obtain ⟨S,sub,sz,rareBound,_⟩ := choose_kept F (4^d*4^r)
  let U := kept F S
  obtain ⟨p,degree,limit,serve⟩ := plan large tail sz U ((kept_le F S).trans input)
  let L := Stage r d m
  obtain ⟨code,layout⟩ := layouts (Stage r d m) (univ : Finset (Bool × Fin d))
  simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at layout
  let t := store p code
  have records (i j : P) : ∃ z : Option (Ticket t),
      if min (U i).card (U j).card ≤ 4^d then z = none
      else ∃ y, z = some y ∧ y.Sound d (4^r) (Fintype.card L) (U i ∩ U j) := by
    by_cases short : min (U i).card (U j).card ≤ 4^d
    · exact ⟨none,by simp [short]⟩
    obtain ⟨s,a,b,ha,hb,ok,forest⟩ := serve i j (by omega) (by omega)
    have eq : S ∩ (U i ∩ U j) = U i ∩ U j := inter_eq_right.mpr
      (fun _ hx => (mem_inter.mp (mem_inter.mp hx).1).2)
    rw [eq] at forest
    obtain ⟨_,_,lo,hi⟩ := ok
    rw [eq] at lo hi
    obtain ⟨z,hz⟩ := ticket p code degree layout (s := s) (i := a) (j := b)
      (by rw [ha,hb,eq]) lo (by omega) forest
    exact ⟨some z,by rw [ite_eq_right short]; exact ⟨z,rfl,hz⟩⟩
  choose record hr using records
  refine ⟨S,sub,sz,rareBound,⟨t,U,(fun i j => (rare F S i j).toList),record,4^d⟩,
    ⟨rfl,rfl,rfl,rfl,?_,hr⟩,?_⟩
  · intro i j
    apply Bank.array_bound (l := bank p code (Labels.key L S)) (Labels.bounded L S)
    simp [bank,layer,Labels.count,L]
  intro s
  have fit := (p s).fit
  have := limit s
  change slots d m (p s).k * side d (p s).k = _ ∧ side d (p s).k ≤ _
  rw [slots,side,← pow_add]
  exact ⟨by congr 1; omega,Nat.pow_le_pow_right (by decide) (by omega)⟩

end Scale
end Shared
