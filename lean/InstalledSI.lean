import ReaderSI
import ArithmeticSI
import GapSI

namespace Shared.Scale
open Finset Filter
variable {X P : Type} [DecidableEq X] [Fintype P] {r m : ℕ}

abbrev Built (r m : ℕ) (X P : Type) := System r (14*r) m X P

theorem four (n : ℕ) : 4^n = (2:ℕ)^(2*n) := by rw [pow_mul]; rfl

def widthLimit (r : ℕ) := 2^(8*r+2)
def maxSide (r : ℕ) := 2^(15*r+3)
def cutoff (r : ℕ) := 2^(28*r)
def keepLimit (r : ℕ) := 2^(30*r)
def physical (r m : ℕ) := 2^(182*r+m)

theorem root_bound {B h : ℕ} (small : (h:ℝ) ≤ (B:ℝ)^beta)
    (lo : 2^(14*r) ≤ B) (hi : B ≤ maxSide r) : h ≤ widthLimit r := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 0 < B from lt_of_lt_of_le (by positivity) lo)
  have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ h)
    (small.trans (Real.rpow_le_rpow_of_exponent_le hb strict.2.le)) 2
  rw [← Real.rpow_mul_natCast (by positivity)] at sq
  norm_num at sq
  have ih : h^2 ≤ B := by exact_mod_cast sq
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  refine ih.trans (hi.trans ?_)
  rw [widthLimit,maxSide,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Ready (a : Engine) (r : ℕ) {A L : Type} {t : Tables X A L} (z : Ticket t) :=
  z.B ≤ maxSide r ∧ z.h ≤ widthLimit r ∧
  (z.h > 0 → a.Charged z.B z.h) ∧ z.Matches (@a.multiply)

structure Installed (a : Engine) (r m : ℕ) (F : P → Finset X) (S : Finset X)
    (I : Built r m X P) : Prop where
  subset : S ⊆ names F
  keptSize : S.card ≤ keepLimit r
  rareSize : keepLimit r * entries F S ≤ N F ^ 2
  certificate : I.Certified F S (14*r) (4^r)
  vectors : ∀ s, I.shared.slots s * I.shared.B s = physical r m
  labelBound : 2 * I.shared.M ≤ 2^(42*r)
  layers : H r m ≤ 2^(4*r)
  ready : ∀ i j z, I.record i j = some z →
    Ready a r z ∧ z.B*z.B ≤ cutoff r + 256*(I.U i ∩ I.U j).card
  correct : I.Correct F (@a.multiply)

variable {a : Engine}

theorem cutoff_eq : 4^(14*r) = cutoff r := by rw [four,cutoff]; congr 1; omega
theorem keep_eq : 4^(14*r)*4^r = keepLimit r := by
  rw [cutoff_eq,cutoff,four,← pow_add,keepLimit]; congr 1; omega

theorem install [Inhabited X] (verified : a.Verified beta)
    (hr : 1 ≤ r) (hm : r+3 ≤ m) (base : a.base ≤ 2^(14*r))
    (fit : Fits r m) (F : P → Finset X) (input : N F ≤ 2^(197*r+m+198)) :
    ∃ S, ∃ I : Built r m X P, Installed a r m F S I := by
  classical
  have big : 64 ≤ 4^(14*r) :=
    Nat.pow_le_pow_right (n := 4) (i := 3) (by decide) (by omega)
  obtain ⟨S,sub,sz,rareB,I,ok,sizes⟩ := reduction big hm F
    (by rw [show 14*r*14+m+r+198 = 197*r+m+198 by omega]; exact input)
  rw [keep_eq] at sz rareB
  have lh : H r m ≤ 2^(4*r) := by
    have l := fit.1; rw [four,show 2*(2*r) = 4*r by omega] at l; exact l
  have labels : 2*I.shared.M ≤ 2^(42*r) := by
    rw [ok.2.2.2.1]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul lh sz)).trans ?_
    rw [keepLimit,← pow_add,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ready (i j : P) (z : Ticket I.shared) (hit : I.record i j = some z) :
      Ready a r z ∧ z.B*z.B ≤ cutoff r + 256*(I.U i ∩ I.U j).card := by
    have record := ok.2.2.2.2.2 i j
    split at record
    · simp [hit] at record
    obtain ⟨y,hy,lo,areaB,thin,hf,hg,_⟩ := record
    have eq := Option.some.inj (hy.symm.trans hit)
    subst y
    have le := fit.2 _ _ lo thin
    have ceil : z.B ≤ maxSide r := by
      rw [maxSide,show 15*r+3 = 14*r+r+3 by omega]; exact (sizes z.s).2
    have lim : 2*I.shared.M ≤ z.B^3 := by
      apply labels.trans
      rw [show 42*r = (14*r)*3 by omega,pow_mul]
      exact Nat.pow_le_pow_left lo _
    have pay := fun hp => verified.2.2 z.B (base.trans lo) z.h hp le
    refine ⟨⟨ceil,root_bound le lo ceil,pay,a.exact_product z.F z.G pay
      (fun i k => (hf i k).trans lim)
      (fun k j => (hg k j).trans (by have : 0 < z.B := lt_of_lt_of_le (by positivity) lo
                                     exact Nat.one_le_pow _ _ this))⟩,?_⟩
    rw [cutoff_eq] at areaB
    exact areaB
  exact ⟨S,I,sub,sz,rareB,ok,fun s => by
    rw [physical,show 182*r = 14*r*13 by omega]; exact (sizes s).1,
    labels,lh,ready,I.query_correct ok (@a.multiply) (fun i j z h => (ready i j z h).1.2.2.2)⟩

theorem uniform (c : ℕ) :
    ∃ a : Engine, a.Verified beta ∧
    ∀ᶠ r : ℕ in atTop, ∀ m, r+3 ≤ m → m ≤ c*r →
    ∀ (X P : Type) [DecidableEq X] [Inhabited X] [Fintype P]
      (F : P → Finset X), N F ≤ 2^(197*r+m+198) →
        ∃ S, ∃ I : Built r m X P, Installed a r m F S I := by
  obtain ⟨a,ha⟩ := Engine.exists_verified strict.1.le strict.2
  refine ⟨a,ha,?_⟩
  filter_upwards [enough c,eventually_ge_atTop 1,eventually_ge_atTop a.base] with r fit hr hb
  intro m lo hi X P _ _ _ F fin
  exact install ha hr lo (hb.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))) (fit m hi) F fin
end Shared.Scale
