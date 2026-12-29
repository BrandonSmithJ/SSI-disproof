import TheoremSI

/-! Finite-word refinement for the private window and walk. Every
subtraction uses the two old words. A leaf lookup retrieves both
endpoints and the name directly from the label. -/
namespace Shared.Words
open Scale Finset
variable {X C : Type} [DecidableEq C] {w : ℕ}
abbrev Word (w : ℕ) := Fin (2^w)
def pack (w n : ℕ) : Word w := ⟨n % 2^w,Nat.mod_lt _ (by positivity)⟩

def store (g : X → C × C) (back : ℕ → X) (label : Word w) :=
  let x := back label.val
  (x,g x)

def write (m : C → Word w) (e : C × C) (k : Word w) :=
  Function.update (Function.update m e.1 (pack w ((m e.1).val-k.val)))
    e.2 (pack w ((m e.2).val-k.val))

def run (table : Word w → X × C × C) (lo hi : Word w) :
    ℕ → List C → (C → Word w) → Option (List X)
  | _,[],_ => some []
  | 0,_::_,_ => none
  | n+1,u::q,m =>
    let word := m u
    if lo ≤ word ∧ word < hi then
      let z := table word
      (run table lo hi n (other z.2 u :: q) (write m z.2 word)).map (z.1 :: ·)
    else run table lo hi n q m

def fits (w : ℕ) (m : C → ℕ) := ∀ u, m u < 2^w
def image (w : ℕ) (m : C → ℕ) := fun u => pack w (m u)

omit [DecidableEq C] in
theorem read {m : C → ℕ} (h : fits w m) (u : C) :
    (image w m u).val = m u := Nat.mod_eq_of_lt (h u)

theorem writes {m : C → ℕ} (h : fits w m) (e : C × C) (k : Word w) :
    write (image w m) e k = image w (lower m e k.val) := by
  funext u
  rw [write,read h,read h]
  simp only [Function.update_apply,image,lower,touches]
  split_ifs <;> grind

theorem simulate (g : X → C × C) (back : ℕ → X) {M : ℕ}
    (bound : 2*M < 2^w) (n : ℕ) (q : List C) {m : C → ℕ} (ok : fits w m) :
    run (store g back) (pack w M) (pack w (2*M)) n q (image w m) = walk g back M n q m := by
  induction n generalizing q m with
  | zero => cases q <;> rfl
  | succ n ih =>
    cases q with
    | nil => rfl
    | cons u q =>
      have lo : (pack w M).val = M := Nat.mod_eq_of_lt (by omega)
      have hi : (pack w (2*M)).val = 2*M := Nat.mod_eq_of_lt bound
      simp only [run,walk,Fin.le_def,Fin.lt_def,lo,hi,store,read ok,writes ok,leaf]
      split
      · rw [ih _ (by intro v; unfold lower; specialize ok v; split <;> omega)]
      exact ih q ok

variable {A L P : Type}
noncomputable def machine {t : Tables X A L} (z : Ticket t) (w : ℕ) (mul : Multiply) :=
  let corr := mul z.F z.G
  let buf := fun p : Cell z.B =>
    let word := pack w (t.square (t.vec z.s true z.i p.1) (t.vec z.s false z.j p.2))
    pack w (word.val - (pack w (corr p.1 p.2)).val)
  run (store (t.edge z.s) t.back) (pack w t.M) (pack w (2*t.M))
    (2*(z.B*z.B)) univ.toList buf

variable [DecidableEq X] [Fintype P] {r m : ℕ} {a : Engine}
  {F : P → Finset X} {S : Finset X} {I : Built r m X P}

theorem private_window (h : Installed a r m F S I)
    {i j : P} {z : Ticket I.shared} (hit : I.record i j = some z) :
    machine z (84*r+4) (@a.multiply) = z.result (@a.multiply) := by
  let t := I.shared
  let width := 84*r+4
  have high : 2*t.M < 2^width := h.labelBound.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by unfold width; omega))
  have sq : 2*t.M^2 < 2^width := by
    have p := Nat.pow_le_pow_left h.labelBound 2
    rw [← pow_mul] at p
    have b : (2*I.shared.M)^2 < 2^width := p.trans_lt
      (Nat.pow_lt_pow_right (by decide) (by unfold width; omega))
    change 2*I.shared.M^2 < _
    nlinarith
  let mem := fun p : Cell z.B => t.square (t.vec z.s true z.i p.1) (t.vec z.s false z.j p.2)
  have fit : fits width mem := fun _ => lt_of_le_of_lt (h.certificate.2.2.2.2.1 _ _) sq
  have sound := h.certificate.2.2.2.2.2 i j
  split at sound
  · simp [hit] at sound
  obtain ⟨y,hy,_,_,_,hf,hg,_⟩ := sound
  have eq := Option.some.inj (hy.symm.trans hit)
  subst y
  let corr := a.multiply z.F z.G
  have fitC (p : Cell z.B) : corr p.1 p.2 < 2^width := by
    have cost := (h.ready i j z hit).1
    have he : corr = z.F * z.G := cost.2.2.2
    rw [he,Matrix.mul_apply]
    have le : (∑ k, z.F p.1 k * z.G k p.2) ≤ z.h * (2*I.shared.M) := by
      simpa using sum_le_sum (s := univ) (fun k _ => Nat.mul_le_mul (hf p.1 k) (hg k p.2))
    refine le.trans_lt ((Nat.mul_le_mul cost.2.1 h.labelBound).trans_lt ?_)
    rw [widthLimit,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by unfold width; omega)
  let buf := fun p : Cell z.B => mem p - corr p.1 p.2
  have ok : fits width buf := fun p => lt_of_le_of_lt (Nat.sub_le _ _) (fit p)
  have exactBuf : (fun p : Cell z.B => pack width
      ((pack width (mem p)).val - (pack width (corr p.1 p.2)).val)) = image width buf := by
    funext p
    change pack width ((mem p % 2^width) - (corr p.1 p.2 % 2^width)) = _
    rw [Nat.mod_eq_of_lt (fit p),Nat.mod_eq_of_lt (fitC p)]; rfl
  exact (congrArg (run (store (t.edge z.s) t.back) (pack width t.M) (pack width (2*t.M))
    (2*(z.B*z.B)) univ.toList) exactBuf).trans (simulate _ _ high _ _ ok)

noncomputable def query (a : Engine) (I : Built r m X P) (i j : P) :=
  let xs := if min (I.U i).card (I.U j).card ≤ I.T then
      some (if (I.U i).card ≤ (I.U j).card then scan (I.U i) (I.U j)
        else scan (I.U j) (I.U i))
    else (I.record i j).bind (fun z => machine z (84*r+4) (@a.multiply))
  xs.map (I.rareList i j ++ ·)

theorem correct (h : Installed a r m F S I) (i j : P) :
    ∃ xs, query a I i j = some xs ∧ Reports xs (F i ∩ F j) := by
  have eq : query a I i j = I.query (@a.multiply) i j := by
    simp only [query,Index.query]
    cases he : I.record i j with
    | none => rfl
    | some z => simp only [Option.bind_some,private_window h he]
  rw [eq]
  exact h.correct i j

end Shared.Words
