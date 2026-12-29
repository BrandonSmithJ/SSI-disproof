import ChargesSI

namespace Shared.Scale
open Filter
variable {X P : Type} [DecidableEq X] [Fintype P] {r m : ℕ}
  {a : Engine} {F : P → Finset X} {S : Finset X} {I : Built r m X P}

local macro "powers" : tactic => `(tactic|
  (simp only [physical,maxSide,widthLimit,keepLimit,limit,pairLimit,words,work,← pow_add]
   exact Nat.pow_le_pow_right (by decide) (by omega)))

theorem Installed.space (h : Installed a r m F S I) (hr : 3 ≤ r)
    (hn : N F ≤ limit r m) : storage a F S I ≤ (12+a.K) * words r m := by
  obtain ⟨rareB,pairB⟩ := h.quotas hn
  have n : N F ≤ words r m := hn.trans (by powers)
  have nk : N F * keepLimit r ≤ words r m :=
    (Nat.mul_le_mul_right _ hn).trans (by powers)
  have hk : H r m * keepLimit r ≤ words r m :=
    (Nat.mul_le_mul_right _ h.layers).trans (by powers)
  have hl : H r m * physical r m ≤ words r m :=
    (Nat.mul_le_mul_right _ h.layers).trans (by powers)
  have q : pairs I ≤ words r m := pairB.trans (by powers)
  have pay : factorCount I ≤ 2*words r m :=
    h.factorSum.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ pairB).trans (by powers)))
  have array : physical r m * physical r m ≤ words r m := by powers
  have scratch : maxSide r * maxSide r ≤ words r m := by powers
  have charge := Nat.mul_le_mul_left (a.K+1) scratch
  dsimp only [storage]
  rw [show 12+a.K = 11+(a.K+1) by omega,add_mul (11:ℕ)]
  omega

theorem Installed.time (h : Installed a r m F S I) (hr : 3 ≤ r)
    (hn : N F ≤ limit r m) (log : levels r m ≤ 2^(2*r)) :
    construction F S I ≤ 132200 * work r m := by
  obtain ⟨rareB,pairB⟩ := h.quotas hn
  have nlog : N F * levels r m ≤ work r m := (Nat.mul_le_mul hn log).trans (by powers)
  have rlog : entries F S * levels r m ≤ work r m := (Nat.mul_le_mul rareB log).trans (by powers)
  have qlog : pairs I * levels r m ≤ work r m := (Nat.mul_le_mul pairB log).trans (by powers)
  have nk : N F * keepLimit r ≤ work r m := (Nat.mul_le_mul_right _ hn).trans (by powers)
  have qk : pairs I * keepLimit r ≤ work r m := (Nat.mul_le_mul_right _ pairB).trans (by powers)
  have sq : N F ^ 2 ≤ work r m := by rw [pow_two]; exact (Nat.mul_le_mul hn hn).trans (by powers)
  have drawingsB := h.areaSum.trans (Nat.mul_le_mul_left _ sq)
  have hkk : H r m * keepLimit r * keepLimit r ≤ work r m :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.layers)).trans (by powers)
  have hh : H r m * H r m * levels r m ≤ work r m :=
    (Nat.mul_le_mul (Nat.mul_le_mul h.layers h.layers) log).trans (by powers)
  have hl : H r m * physical r m * levels r m ≤ work r m :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ h.layers) log).trans (by powers)
  have array : physical r m * physical r m ≤ work r m := by powers
  have hkl : H r m * keepLimit r * physical r m ≤ work r m :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.layers)).trans (by powers)
  have endCost : H r m * keepLimit r * (pairs I * maxSide r) ≤ work r m :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ h.layers) (Nat.mul_le_mul_right _ pairB)).trans
      (by powers)
  dsimp only [construction]
  rw [add_mul,add_mul,mul_add (H r m * keepLimit r)]
  omega

theorem small_log (c : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ m ≤ c*r, levels r m ≤ 2^(2*r) := by
  filter_upwards [absorb (q := 4) (by norm_num) (397+c),eventually_ge_atTop 1] with r h hr
  intro m hm
  have le : (397+c)*r^2 ≤ 4^r := by exact_mod_cast h
  rw [four] at le; unfold levels
  apply le_trans _ le
  nlinarith [Nat.mul_le_mul_left (397+c) (show r ≤ r^2 by nlinarith)]

def Budget (a : Engine) (r m : ℕ) (F : P → Finset X) (S : Finset X) (I : Built r m X P) :=
  Installed a r m F S I ∧ storage a F S I ≤ (12+a.K)*words r m ∧
  construction F S I ≤ 132200*work r m ∧
  ∀ i j, search a F I i j ≤ (2+256*(3+a.K))*(cutoff r + (F i ∩ F j).card)

theorem local_index (c : ℕ) :
    ∃ a : Engine, a.Verified beta ∧
    ∀ᶠ r : ℕ in atTop, ∀ m, r+3 ≤ m → m ≤ c*r →
    ∀ (X P : Type) [DecidableEq X] [Inhabited X] [Fintype P]
      (F : P → Finset X), N F ≤ limit r m →
        ∃ S, ∃ I : Built r m X P, Budget a r m F S I := by
  obtain ⟨a,h,all⟩ := uniform c
  refine ⟨a,h,?_⟩
  filter_upwards [all,small_log c,eventually_ge_atTop 3] with r installed log hr
  intro m fit bound X P _ _ _ F hn
  obtain ⟨S,I,ok⟩ := installed m fit bound X P F hn
  have small := log m bound
  exact ⟨S,I,ok,ok.space hr hn,ok.time hr hn small,ok.query_bound
    (small.trans (Nat.pow_le_pow_right (by decide) (by omega)))⟩

end Shared.Scale
