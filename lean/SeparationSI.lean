import WordsSI

namespace Shared
open Scale Filter

theorem negligible (A k : ℕ) :
    ∀ᶠ r : ℕ in atTop, A * r^k < 2^r := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1:ℝ) < 2)).const_mul (A:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with r hr
  change (A:ℝ) * ((r:ℝ)^k / 2^r) < 1 at hr
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hr
  exact_mod_cast hr

/-- A strict gap beating every fixed polylogarithmic loss. This is a
statement about the explicit charges, including the matrix tariff. -/
theorem separation :
    ∃ a : Engine, a.Verified beta ∧ ∀ C k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ r : ℕ, 2^(198*r) ≤ n ∧ n < 2^(198*(r+1)) ∧ 84*r+4 ≤ Nat.log 2 n ∧
      ∀ (X P : Type) [DecidableEq X] [Inhabited X] [Fintype P]
        (F : P → Finset X), N F ≤ n →
      ∃ S, ∃ I : Built r (r+3) X P, Installed a r (r+3) F S I ∧
        C*(1+Nat.log 2 n)^k * storage a F S I * cutoff r < n^2 ∧
        construction F S I ≤ (132200*2^402)*n^2 ∧
        ∀ i j, search a F I i j ≤ (2+256*(3+a.K))*(cutoff r + (F i ∩ F j).card) ∧
          ∃ xs, Words.query a I i j = some xs ∧ Reports xs (F i ∩ F j) := by
  obtain ⟨a,ha,h⟩ := local_index 4
  refine ⟨a,ha,fun C k => ?_⟩
  let A := C * 396^k * (12+a.K) * 2^402
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h.and (negligible A k))
  filter_upwards [eventually_ge_atTop ((2^198)^(b+1):ℕ)] with n hn
  let r := Nat.log (2^198) n
  have pos : n ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
  have lo : 2^(198*r) ≤ n := by rw [pow_mul]; exact Nat.pow_log_le_self _ pos
  have hi : n < 2^(198*(r+1)) := by rw [pow_mul]; exact Nat.lt_pow_succ_log_self (by decide) _
  have hr : b+1 ≤ r := by
    rw [pow_mul] at hi
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ)^198)).mp
      (lt_of_le_of_lt hn hi))
  have bits : 198*r ≤ Nat.log 2 n :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (lt_of_le_of_lt lo (Nat.lt_pow_succ_log_self (by decide) _)) |> Nat.le_of_lt_succ
  obtain ⟨build,gap⟩ := hb r (by omega)
  refine ⟨r,lo,hi,by omega,?_⟩
  intro X P _ _ _ F hf
  have cap : N F ≤ limit r (r+3) := hf.trans (hi.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨S,I,ok,st,ct,qt⟩ := build (r+3) le_rfl (by omega) X P F cap
  refine ⟨S,I,ok,?_,?_,fun i j => ⟨qt i j,Words.correct ok i j⟩⟩
  · have upper : 1+Nat.log 2 n ≤ 396*r := by
      have := Nat.log_lt_of_lt_pow pos hi
      omega
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper k)) st)) ?_
    have w : words r (r+3) = 2^402 * 2^(366*r) := by
      rw [words,← pow_add]; exact congrArg (fun e : ℕ => 2^e) (by omega)
    rw [w,mul_pow,cutoff]
    calc
      _ = A*r^k * (2^(366*r)*2^(28*r)) := by
        unfold A; simp only [mul_comm,mul_left_comm,mul_assoc]
      _ < 2^r * (2^(366*r)*2^(28*r)) := Nat.mul_lt_mul_of_pos_right gap (by positivity)
      _ ≤ _ := by
        refine le_trans ?_ (Nat.pow_le_pow_left lo 2)
        rw [← pow_add,← pow_add,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_assoc]
  refine ct.trans (Nat.mul_le_mul_left _ ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2))
  rw [work,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Shared
