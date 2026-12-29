import BoundsSI

namespace Shared
open Filter Scale

theorem exponent (r n k : ℕ) (lo : 2^(198*r) ≤ n) :
    ((2^(2*k*r) : ℕ) : ℝ) ≤ (n:ℝ)^((k:ℝ)/99) := by
  refine le_trans (b := ((2:ℝ)^(198*r:ℕ))^((k:ℝ)/99)) ?_
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast lo) (by positivity))
  rw [← Real.rpow_natCast_mul (by norm_num),
    show (↑(198*r:ℕ):ℝ)*((k:ℝ)/99) = ↑(2*k*r:ℕ) by push_cast; ring,Real.rpow_natCast]
  exact le_of_eq (by push_cast; rfl)

theorem lift_cost {x u p : ℕ} (c : ℕ) {b : ℝ} (hu : (u:ℝ) ≤ b)
    (h : x ≤ c*(u+p)) : (x:ℝ) ≤ c*(b+p) := by
  exact (Nat.cast_le.mpr h).trans (by
    push_cast; exact mul_le_mul_of_nonneg_left (add_le_add_left hu _) (by positivity))

set_option maxHeartbeats 600000 in
/-- Uniform supplier, then input size, then an arbitrary family, then
one index serving all ordered pairs. Costs are those of ChargesSI. -/
theorem reporting :
    ∃ a : Engine, a.Verified beta ∧ 0 < beta ∧ beta < 1/2 ∧
    ∀ᶠ n : ℕ in atTop,
    ∀ (X P : Type) [DecidableEq X] [Inhabited X] [Fintype P]
      (F : P → Finset X), N F ≤ n →
      ∃ (r : ℕ) (S : Finset X) (I : Built r (r+3) X P),
        2^(198*r) ≤ n ∧ n < 2^(198*(r+1)) ∧
        Installed a r (r+3) F S I ∧
        I.Correct F (@a.multiply) ∧
        construction F S I ≤ (132200*2^402)*n^2 ∧
        (storage a F S I : ℝ) ≤ (12+(a.K:ℝ))*2^402*(n:ℝ)^((183:ℝ)/99) ∧
        ∀ i j, (search a F I i j : ℝ) ≤
          (2+256*(3+(a.K:ℝ)))*((n:ℝ)^((14:ℝ)/99) + (F i ∩ F j).card) := by
  obtain ⟨a,ha,h⟩ := local_index 4
  obtain ⟨n₀,all⟩ := eventually_atTop.mp h
  refine ⟨a,ha,strict.1,strict.2,?_⟩
  filter_upwards [eventually_ge_atTop ((2^198)^(n₀+1):ℕ)] with n hn
  let r := Nat.log (2^198) n
  have pos : n ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
  have lo : 2^(198*r) ≤ n := by rw [pow_mul]; exact Nat.pow_log_le_self _ pos
  have hi : n < 2^(198*(r+1)) := by rw [pow_mul]; exact Nat.lt_pow_succ_log_self (by decide) _
  have hr : n₀+1 ≤ r := by
    rw [pow_mul] at hi
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ)^198)).mp
      (lt_of_le_of_lt hn hi))
  intro X P _ _ _ F hf
  have cap : N F ≤ limit r (r+3) := hf.trans (hi.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨S,I,ok,st,ct,qt⟩ := all r (by omega) (r+3) le_rfl (by omega) X P F cap
  refine ⟨r,S,I,lo,hi,ok,ok.correct,?_,?_,?_⟩
  · rw [mul_assoc]
    refine ct.trans (Nat.mul_le_mul_left _ ?_)
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2))
    rw [work,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have eq : words r (r+3) = 2^402*2^(2*183*r) := by
      rw [words,← pow_add]; exact congrArg (fun e : ℕ => 2^e) (by omega)
    rw [eq,← mul_assoc] at st
    have h183 := exponent r n 183 lo
    simp only [Nat.cast_ofNat] at h183
    have lifted := lift_cost (p := 0) ((12+a.K)*2^402) h183 st
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_zero,add_zero] using lifted
  intro i j
  have h14 := exponent r n 14 lo
  simp only [Nat.cast_ofNat] at h14
  have lifted := lift_cost (p := (F i ∩ F j).card) (2+256*(3+a.K)) h14 (qt i j)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using lifted

end Shared
