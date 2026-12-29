import PartitionSI

namespace Shared.Parts
open Scale Filter Real
noncomputable def saving (τ : ℝ) := min (τ/14) ((1-τ)/85)
noncomputable def overhead (n : ℕ) (τ : ℝ) := ⌈(n:ℝ)^τ⌉₊

structure Regime (n T c r m D J : ℕ) : Prop where
  tail : r+3 ≤ m
  linear : m ≤ c*r
  positive : 0 < D
  fits : D ≤ limit r m
  capacity : n ≤ 2*J*D
  logarithm : Nat.log 2 n + 1 ≤ cutoff r
  time : J * cutoff r ≤ T
  work : J * Scale.work r m ≤ 2^402 * n^2
  memory : J * words r m * T * 4^r ≤ 2^403 * n^2
  extra : T * 4^r ≤ 2*n
  scan : cutoff r ≤ n

def digits (l t : ℕ) := min (t/28) ((l-t)/170)

theorem regime {n T l t r c : ℕ} (pn : 2^l ≤ n) (sn : n < 2^(l+1))
    (pt : 2^t ≤ T) (st : T < 2^(t+1)) (tl : t ≤ l) (hr : r = digits l t)
    (hc : l+3 ≤ c*r) (hl : l+1 ≤ cutoff r) :
    Regime n T c r (l-t-169*r+3) (2^(l-t+28*r)) (2^(t-28*r)) := by
  unfold digits at hr
  have h1 : 28*r ≤ t := by omega
  have h2 : 170*r ≤ l-t := by omega
  constructor
  · omega
  · omega
  · positivity
  · unfold limit; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [mul_assoc,← pow_add,← pow_succ']
    exact sn.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · have lt := Nat.log_lt_of_lt_pow (show n ≠ 0 from (lt_of_lt_of_le (by positivity) pn).ne') sn
    omega
  · rw [cutoff,← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans pt
  · refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pn 2))
    rw [Scale.work,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ st.le)).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pn 2))
    simp only [words,four,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine (Nat.mul_le_mul_right _ st.le).trans (le_trans ?_ (Nat.mul_le_mul_left _ pn))
    rw [four,← pow_add,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact (Nat.pow_le_pow_right (by decide) (by omega)).trans pn

theorem precision {n l t : ℕ} {τ : ℝ} (pos : 0 < τ) (lt : τ < 1)
    (hn : 1 ≤ n) (sn : n < 2^(l+1)) (pt : 2^t ≤ overhead n τ)
    (st : overhead n τ < 2^(t+1)) (tl : t ≤ l) :
    (n:ℝ)^saving τ ≤ (2:ℝ)^(2*digits l t+3:ℕ) := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nz : (0:ℝ) < n := by linarith
  have e := min_le_left (τ/14) ((1-τ)/85)
  have e' := min_le_right (τ/14) ((1-τ)/85)
  let r := digits l t
  by_cases small : t/28 ≤ (l-t)/170
  · have h : t+1 ≤ (2*r+3)*14 := by unfold r digits; omega
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 14 ≠ 0)).mp
    rw [← rpow_mul_natCast nz.le,← pow_mul]
    refine (rpow_le_rpow_of_exponent_le one (show saving τ * (↑(14:ℕ):ℝ) ≤ τ by
      unfold saving; push_cast; linarith)).trans ?_
    have ht : (n:ℝ)^τ ≤ overhead n τ := Nat.le_ceil _
    exact ht.trans (by exact_mod_cast st.le.trans (Nat.pow_le_pow_right (by decide) h))
  have h : l+2 ≤ (2*r+3)*85+t := by unfold r digits; omega
  have y : (1:ℝ) ≤ (n:ℝ)^τ := one_le_rpow one pos.le
  have hceil : (2:ℝ)^t ≤ 2*(n:ℝ)^τ := by
    have le : (2:ℝ)^t ≤ (overhead n τ:ℝ) := by exact_mod_cast pt
    have up : (overhead n τ:ℝ) < (n:ℝ)^τ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 85 ≠ 0)).mp
  rw [← rpow_mul_natCast nz.le,← pow_mul]
  refine (rpow_le_rpow_of_exponent_le one (show saving τ * (↑(85:ℕ):ℝ) ≤ 1-τ by
    unfold saving; push_cast; linarith)).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < 2*(n:ℝ)^τ by positivity)
  calc
    _ = 2*(n:ℝ) := by rw [mul_left_comm,← rpow_add nz,sub_add_cancel,rpow_one]
    _ ≤ (2:ℝ)^(l+2) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left (by exact_mod_cast sn.le) (by norm_num)
    _ ≤ (2:ℝ)^((2*r+3)*85+t) := pow_le_pow_right₀ (by norm_num) h
    _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_left hceil (by positivity)

theorem regimes {τ : ℝ} (pos : 0 < τ) (small : τ < 1) :
    ∃ c : ℕ, ∀ b : ℕ, ∀ᶠ n : ℕ in atTop, ∃ r m D J : ℕ, b ≤ r ∧
      Regime n (overhead n τ) c r m D J ∧ (n:ℝ)^saving τ ≤ 8*((4^r:ℕ):ℝ) := by
  have ep : 0 < saving τ := lt_min (by positivity) (by linarith)
  obtain ⟨k,hk⟩ := exists_nat_gt (saving τ)⁻¹
  let c := 5*k+3
  refine ⟨c,fun b => ?_⟩
  obtain ⟨u,hu⟩ := eventually_atTop.mp (small_log c)
  let v := b+u+1
  filter_upwards [eventually_ge_atTop (2^((2*v+3)*k+1):ℕ)] with n hn
  have nz : 0 < n := lt_of_lt_of_le (by positivity) hn
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from nz)
  have tpos : 0 < overhead n τ := Nat.ceil_pos.mpr (by positivity)
  have tlo : overhead n τ ≤ n := Nat.ceil_le.mpr (by
    simpa using rpow_le_rpow_of_exponent_le one small.le)
  let l := Nat.log 2 n
  let t := Nat.log 2 (overhead n τ)
  have tl : t ≤ l := Nat.log_mono_right tlo
  have pn : 2^l ≤ n := Nat.pow_log_le_self _ nz.ne'
  have sn : n < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have pt : 2^t ≤ overhead n τ := Nat.pow_log_le_self _ tpos.ne'
  have st : overhead n τ < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
  let r := digits l t
  have le := precision pos small nz sn pt st tl
  have high : n ≤ 2^((2*r+3)*k) := by
    have h : (n:ℝ) ≤ ((2:ℝ)^(2*r+3:ℕ))^k := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) le k)
      rw [← rpow_mul_natCast (by positivity)]
      have h' := (inv_lt_iff_one_lt_mul₀ ep).mp hk
      simpa [mul_comm] using rpow_le_rpow_of_exponent_le one h'.le
    rw [pow_mul]; exact_mod_cast h
  have hr : v < r := by
    by_contra! bad
    have cmp := Nat.mul_le_mul_right k (show 2*r+3 ≤ 2*v+3 by omega)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hn.trans high)
    omega
  have hc : l+3 ≤ c*r := by
    have le' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (pn.trans high)
    unfold c; nlinarith
  have log : l+1 ≤ cutoff r := by
    have h := hu r (by unfold v at hr; omega) l (by omega)
    refine le_trans (b := levels r l) (by unfold levels; omega) (h.trans ?_)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨r,_,_,_,by unfold v at hr; omega,regime pn sn pt st tl rfl hc log,?_⟩
  rw [four,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_add,mul_comm] at le
  norm_num at le
  exact le

end Shared.Parts
