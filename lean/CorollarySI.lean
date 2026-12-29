import RegimeSI

namespace Shared.Parts
open Finset Scale Filter
variable {X P : Type} [DecidableEq X] [Fintype P]
  {a : Engine} {F : P → Finset X} {r m n T D J c : ℕ}

/- The envelopes reserve the maximum local budget for every part.
The additional N words cover all supports, N*U covers sorting them.
By Packed, every indexed part has a Budget certificate; supports use
two identifier searches. Part answers are disjoint by construction. -/
def spaceFee (a : Engine) (n : ℕ) (ps : List (Part r m X P)) :=
  n + ps.length * ((12+a.K) * words r m)
def buildFee (n : ℕ) (ps : List (Part r m X P)) :=
  n * cutoff r + ps.length * (132200 * work r m)
def queryFee (a : Engine) (ps : List (Part r m X P)) (p : ℕ) :=
  (2+256*(3+a.K))*(ps.length * cutoff r + p)

omit [DecidableEq X] [Fintype P] in
theorem accounting (h : Regime n T c r m D J)
    {ps : List (Part r m X P)} (short : ps.length * D ≤ 2*n + D)
    (a : Engine) :
    buildFee n ps ≤ (1+5*132200*2^402)*n^2 ∧
    spaceFee a n ps * T * 4^r ≤ (2+5*(12+a.K)*2^403)*n^2 ∧
    ∀ p, queryFee a ps p ≤ (2+256*(3+a.K))*5*(T+p) := by
  have cap := h.capacity
  have jp : 0 < J := by
    have pos := h.scan
    have u : 0 < cutoff r := by unfold cutoff; positivity
    by_contra! bad
    have : J = 0 := by omega
    simp [this] at cap
    omega
  have cnt : ps.length ≤ 5*J := by
    apply Nat.le_of_mul_le_mul_right _ h.positive
    have : D ≤ J*D := by simpa using Nat.mul_le_mul_right D (show 1 ≤ J from jp)
    rw [mul_assoc] at cap ⊢
    omega
  constructor
  · rw [buildFee,add_mul,one_mul]
    apply Nat.add_le_add
    · rw [pow_two]; exact Nat.mul_le_mul_left _ h.scan
    refine (Nat.mul_le_mul_right _ cnt).trans ?_
    exact le_trans (le_of_eq (by ring : 5*J*(132200*work r m) = 5*132200*(J*work r m)))
      ((Nat.mul_le_mul_left _ h.work).trans (le_of_eq (mul_assoc _ _ _).symm))
  constructor
  · rw [spaceFee,add_mul,add_mul,add_mul 2]
    apply Nat.add_le_add
    · rw [mul_assoc]
      exact (Nat.mul_le_mul_left n h.extra).trans (le_of_eq (by ring))
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cnt))).trans ?_
    refine le_trans ?_ ((Nat.mul_le_mul_left (5*(12+a.K)) h.memory).trans
      (le_of_eq (mul_assoc _ _ _).symm))
    exact le_of_eq (by ring)
  intro p
  rw [queryFee,mul_assoc _ 5]
  apply Nat.mul_le_mul_left
  have le := Nat.mul_le_mul_right (cutoff r) cnt
  rw [mul_assoc] at le
  have := h.time
  omega

theorem saving_bound {x A : ℕ} {ε : ℝ} (hn : 0 < n)
    (prec : (n:ℝ)^ε ≤ 8*((4^r:ℕ):ℝ))
    (size : x*T*4^r ≤ A*n^2) :
    (x:ℝ)*T ≤ 8*A*(n:ℝ)^((2:ℝ)-ε) := by
  have nz : 0 < (n:ℝ) := by positivity
  rw [Real.rpow_sub nz,Real.rpow_two,← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left prec (by positivity : (0:ℝ) ≤ (x:ℝ)*T)).trans ?_
  have h : (x:ℝ)*T*((4^r:ℕ):ℝ) ≤ A*(n:ℝ)^2 := by exact_mod_cast size
  linarith

theorem full_range {τ : ℝ} (pos : 0 < τ) (lt : τ < 1) :
    ∃ a : Engine, a.Verified beta ∧
    ∀ᶠ n : ℕ in atTop,
    ∀ (X P : Type) [DecidableEq X] [Inhabited X] [Fintype P]
      (F : P → Finset X), N F ≤ n →
      ∃ (r m D : ℕ) (ps : List (Part r m X P)),
        Packed a F D r m (names F) ps ∧
        Nat.log 2 n + 1 ≤ cutoff r ∧
        buildFee n ps ≤ (1+5*132200*2^402)*n^2 ∧
        (spaceFee a n ps:ℝ)*overhead n τ ≤
          8*((2+5*(12+a.K)*2^403:ℕ):ℝ)*(n:ℝ)^((2:ℝ)-saving τ) ∧
        ∀ i j, queryFee a ps (F i ∩ F j).card ≤
          (2+256*(3+a.K))*5*(overhead n τ+(F i ∩ F j).card) ∧
          ∃ xs, query a i j ps = some xs ∧ Reports xs (F i ∩ F j) := by
  obtain ⟨c,reg⟩ := regimes pos lt
  obtain ⟨a,ha,index⟩ := local_index c
  obtain ⟨b,ready⟩ := eventually_atTop.mp index
  refine ⟨a,ha,?_⟩
  filter_upwards [reg b,eventually_ge_atTop 1] with n good hn
  obtain ⟨r,m,D,J,large,h,prec⟩ := good
  intro X P _ _ _ F size
  have sub (U : Finset X) (fit : load F U ≤ D) :=
    ready r large m h.tail h.linear X P (kept F U) ((localSize F U).le.trans (fit.trans h.fits))
  obtain ⟨ps,valid,len⟩ := assemble h.positive sub (names F)
  rw [load,frequencies] at len
  obtain ⟨time,memory,search⟩ := accounting h (ps := ps) (by omega) a
  exact ⟨r,m,D,ps,valid,h.logarithm,time,saving_bound hn prec memory,
    fun i j => ⟨search _,all_names valid i j⟩⟩

end Shared.Parts
