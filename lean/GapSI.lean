import GroupsSI
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Shared.Scale
open Finset Real Filter

def H (r m : ℕ) := Fintype.card (Stage r (14*r) m)
def prefactor (c : ℕ) := 2^418 * 5 * (337+2*c)

/-- Counting all slots, including unused stages. A second factor linear
in r is harmless: we absorb both factors in the strict exponent gap. -/
theorem count {r m c : ℕ} (hr : 1 ≤ r) (hm : m ≤ c*r) :
    H r m ≤ prefactor c * r^2 * 4^r := by
  have atSize (k : Fin (r+4)) : groups r k ≤ 2^209 * 2^r := by
    rw [groups,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have rd : rounds (14*r) m ≤ (337+2*c)*r := by unfold rounds; nlinarith
  have est (k : Fin (r+4)) :
      Fintype.card (Fin (groups r k) × Fin (groups r k) × Fin (rounds (14*r) m)) ≤
      (2^209 * 2^r) * ((2^209 * 2^r) * ((337+2*c)*r)) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul (atSize k) (Nat.mul_le_mul (atSize k) rd)
  rw [H,Fintype.card_sigma]
  refine (sum_le_sum (s := univ) (fun k _ => est k)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  apply le_trans (Nat.mul_le_mul_right _ (show r+4 ≤ 5*r by omega))
  rw [show 4^r = 2^r * 2^r by rw [← mul_pow]; rfl, prefactor]
  rw [show (2:ℕ)^418 = 2^209 * 2^209 by rw [← pow_add]]
  exact le_of_eq (by ring)

noncomputable def rate : ℝ := 12799/100
noncomputable def growth : ℝ := 16*(14/13)^28
noncomputable def beta : ℝ := logb 2 rate / 14

theorem strict : 0 < beta ∧ beta < 1/2 := by
  have big : 1 < rate := by norm_num [rate]
  refine ⟨div_pos (logb_pos (by norm_num) big) (by norm_num),?_⟩
  have lt : logb 2 rate < (7:ℕ) := by
    rw [logb_lt_iff_lt_rpow (by norm_num) (by linarith),rpow_natCast]
    norm_num [rate]
  unfold beta; norm_num at lt; linarith

theorem absorb {q : ℝ} (hq : 1 < q) (A : ℕ) :
    ∀ᶠ r : ℕ in atTop, (A:ℝ)*r^2 ≤ q^r := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 hq).const_mul (A:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with r hr
  change (A:ℝ) * ((r:ℝ)^2/q^r) < 1 at hr
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (by linarith : 0 < q) r),one_mul] at hr
  exact hr.le

theorem rate_pow (r : ℕ) : rate^r = ((2:ℝ)^(14*r : ℕ))^beta := by
  rw [← rpow_natCast_mul (by norm_num),show ((↑(14*r:ℕ):ℝ)*beta) = logb 2 rate * r by
    unfold beta; push_cast; ring, rpow_mul_natCast (by norm_num),
    rpow_logb (by norm_num) (by norm_num) (by norm_num [rate])]

def Fits (r m : ℕ) : Prop :=
  H r m ≤ 4^(2*r) ∧ ∀ h B : ℕ, 2^(14*r) ≤ B →
    13^(2*(14*r)) * h ≤ 288*4^r*H r m*14^(2*(14*r)) → (h:ℝ) ≤ (B:ℝ)^beta

theorem enough (c : ℕ) : ∀ᶠ r : ℕ in atTop, ∀ m ≤ c*r, Fits r m := by
  have ratio : 1 < rate / growth := by norm_num [rate,growth]
  filter_upwards [eventually_ge_atTop 1, absorb ratio (288*prefactor c),
    absorb (q := 4) (by norm_num) (prefactor c)] with r hr gap spare
  intro m hm
  have layers := count hr hm
  constructor
  · have le : prefactor c * r^2 ≤ 4^r := by exact_mod_cast spare
    refine layers.trans ((Nat.mul_le_mul_right _ le).trans (le_of_eq ?_))
    rw [← pow_add,two_mul]
  intro h B hb hw
  have le := hw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ layers))
  rw [show 2*(14*r) = 28*r by omega,pow_mul,pow_mul 14] at le
  have realLe : ((13:ℝ)^28)^r*h ≤
      288*4^r*(prefactor c * (r:ℝ)^2 * 4^r)*((14:ℝ)^28)^r := by exact_mod_cast le
  have gp : 0 < growth := by norm_num [growth]
  rw [div_pow,le_div_iff₀ (pow_pos gp _)] at gap
  have hg : (h:ℝ) ≤ (↑(288*prefactor c:ℕ):ℝ) * (r:ℝ)^2 * growth^r := by
    rw [growth,mul_pow,div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,
      le_div_iff₀ (by positivity),show (16:ℝ)^r = 4^r * 4^r by rw [← mul_pow]; norm_num]
    push_cast
    linarith
  refine hg.trans (gap.trans ?_)
  rw [rate_pow]
  exact rpow_le_rpow (by positivity) (by exact_mod_cast hb) strict.1.le

end Shared.Scale
