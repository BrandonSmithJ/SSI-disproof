import InstalledSI

/-! Explicit counts in the manuscript's array and loop model. These are
not timings for evaluation of the Lean functions. Array views, lookups,
and word operations are unit cost; the product has the imported tariff. -/
namespace Shared.Scale
open Finset
variable {X P : Type} [DecidableEq X] [Fintype P] {r m : ℕ}
  {a : Engine} {F : P → Finset X} {S : Finset X} {I : Built r m X P}

def levels (r m : ℕ) := 197*r+m+200
def limit (r m : ℕ) := 2^(197*r+m+198)
def words (r m : ℕ) := 2^(364*r+2*m+396)
def work (r m : ℕ) := 2^(394*r+2*m+396)
def pairLimit (r m : ℕ) := 2^(338*r+2*m+396)

def pairs (I : Built r m X P) := #{i | I.T < (I.U i).card} ^ 2
def windowArea (I : Built r m X P) (i j : P) :=
  match I.record i j with
  | none => 0
  | some z => z.B*z.B
def factors (I : Built r m X P) (i j : P) :=
  match I.record i j with
  | none => 0
  | some z => 2*(z.B*z.h)
def factorCount (I : Built r m X P) := ∑ i, ∑ j, factors I i j
def areaCost (I : Built r m X P) := ∑ i, ∑ j, (windowArea I i j)^2

def storage (a : Engine) (F : P → Finset X) (S : Finset X) (I : Built r m X P) :=
  let L := physical r m
  let K := keepLimit r
  let H' := H r m
  N F + entries F S + N F*K + H'*K + 2*(H'*L) + pairs I + factorCount I +
    2*(L*L) + (a.K+1)*(maxSide r*maxSide r)

def construction (F : P → Finset X) (S : Finset X) (I : Built r m X P) :=
  let L := physical r m
  let K := keepLimit r
  let H' := H r m
  let log := levels r m
  (N F + entries F S + pairs I)*log + N F*K + 3*(pairs I*K) +
    2*areaCost I + 64*(H'*K*K) + H'*H'*log + H'*L*log +
    L*L + 2*(H'*K*(L + pairs I*maxSide r))

def search (a : Engine) (F : P → Finset X) (I : Built r m X P) (i j : P) :=
  levels r m + I.T + (F i ∩ F j).card + (3+a.K)*windowArea I i j

theorem repeated {n : ℕ} (q : ℕ → ℕ) (step : ∀ i < n, 2*q (i+1) ≤ q i) :
    (∑ i ∈ range (n+1), q i) + q n ≤ 2*q 0 := by
  induction n with
  | zero => simp [two_mul]
  | succ n ih =>
    have h := ih (fun i hi => step i (by omega))
    have := step n (by omega)
    rw [sum_range_succ]
    omega

namespace Installed
variable (h : Installed a r m F S I)
include h

theorem long (i j : P) (z : Ticket I.shared) (hit : I.record i j = some z) :
    cutoff r < (I.U i).card ∧ cutoff r < (I.U j).card := by
  have bound := h.certificate.2.2.2.2.2 i j
  have he := h.certificate.1
  rw [cutoff_eq] at he
  split at bound
  · simp [hit] at bound
  omega

theorem areaSum : areaCost I ≤ 257^2 * (N F)^2 := by
  have each (i j : P) : (windowArea I i j)^2 ≤ 257^2 * ((F i).card*(F j).card) := by
    rw [windowArea]
    split
    · simp
    next z hit =>
      obtain ⟨hi,hj⟩ := h.long i j z hit
      have le := (h.ready i j z hit).2
      have si : (I.U i ∩ I.U j).card ≤ (I.U i).card := card_le_card inter_subset_left
      have sj : (I.U i ∩ I.U j).card ≤ (I.U j).card := card_le_card inter_subset_right
      have sub (u : P) : (I.U u).card ≤ (F u).card := by
        rw [h.certificate.2.1]; exact card_le_card inter_subset_left
      have := sub i
      have := sub j
      rw [pow_two,pow_two,mul_mul_mul_comm 257]
      exact Nat.mul_le_mul (by omega) (by omega)
  unfold areaCost
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => each i j).trans ?_
  simp only [← mul_sum,← sum_mul,N,pow_two]
  exact le_rfl

theorem factorSum : factorCount I ≤ 2 * (pairs I * (maxSide r * widthLimit r)) := by
  let big := univ.filter fun i => I.T < (I.U i).card
  have onlyLong (i j : P) (hit : factors I i j ≠ 0) : i ∈ big ∧ j ∈ big := by
    unfold factors at hit
    split at hit
    · contradiction
    next z hz =>
      have p := h.long i j z hz
      simp [big,h.certificate.1,cutoff_eq,p]
  have row (i : P) : ∑ j ∈ big, factors I i j = ∑ j, factors I i j :=
    sum_subset (subset_univ _) fun j _ hn => by
      by_contra nz; exact hn (onlyLong i j nz).2
  have outside (i : P) (_ : i ∈ univ) (hn : i ∉ big) : ∑ j, factors I i j = 0 :=
    sum_eq_zero fun j _ => by by_contra nz; exact hn (onlyLong i j nz).1
  rw [factorCount,← sum_subset (subset_univ _) outside]
  calc
    _ ≤ ∑ _i ∈ big, ∑ _j ∈ big, 2*(maxSide r*widthLimit r) := by
      apply sum_le_sum; intro i _
      rw [← row]
      apply sum_le_sum; intro j _
      unfold factors; split
      · exact Nat.zero_le _
      next z hit =>
        have val := (h.ready i j z hit).1
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul val.1 val.2.1)
    _ = _ := by rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul]; unfold big pairs; ring

theorem query_bound (log : levels r m ≤ cutoff r) (i j : P) :
    search a F I i j ≤ (2+256*(3+a.K))*(cutoff r + (F i ∩ F j).card) := by
  have le : windowArea I i j ≤ cutoff r + 256*(F i ∩ F j).card := by
    unfold windowArea; split
    · exact Nat.zero_le _
    next z hit =>
      refine (h.ready i j z hit).2.trans ?_
      rw [h.certificate.2.1]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _
        (card_le_card (inter_subset_inter inter_subset_left inter_subset_left))) _
  rw [search,h.certificate.1,cutoff_eq]
  nlinarith [Nat.mul_le_mul_left (3+a.K) le]

theorem quotas (hn : N F ≤ limit r m) :
    entries F S ≤ words r m ∧ pairs I ≤ pairLimit r m := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < keepLimit r by unfold keepLimit; positivity)
    refine h.rareSize.trans ((Nat.pow_le_pow_left hn 2).trans (le_of_eq ?_))
    rw [keepLimit,words,limit,← pow_add,← pow_mul]
    congr 1; omega
  have size : N I.U ≤ limit r m := by rw [h.certificate.2.1]; exact (kept_le F S).trans hn
  have l := (long_count I.U I.T).trans size
  have le : #{i | I.T < (I.U i).card} ≤ 2^(169*r+m+198) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < I.T by rw [h.certificate.1]; positivity)
    refine l.trans (le_of_eq ?_)
    rw [h.certificate.1,cutoff_eq,cutoff,limit,← pow_add]
    congr 1; omega
  refine (Nat.pow_le_pow_left le 2).trans (le_of_eq ?_)
  rw [pairLimit,← pow_mul]
  exact congrArg (fun n : ℕ => 2^n) (by omega)

end Installed
end Shared.Scale
