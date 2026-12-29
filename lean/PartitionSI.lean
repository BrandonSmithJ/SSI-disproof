import TheoremSI

namespace Shared.Parts
open Finset Scale
variable {X P : Type} [DecidableEq X] [Fintype P]
  {r m D : ℕ} {a : Engine} {F : P → Finset X}

def load (F : P → Finset X) (U : Finset X) := ∑ x ∈ U, freq F x

theorem localSize (F : P → Finset X) (U : Finset X) : N (kept F U) = load F U := by
  unfold load
  simp only [freq,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter,filter_mem_eq_inter,inter_comm]; rfl

/-- Stop packing once a part is half full. A name large enough on its
own gets a singleton part, or a support list if it exceeds D. -/
theorem chunk {U : Finset X} (hd : 0 < D) (large : D ≤ 2*load F U) :
    ∃ V ⊆ U, D ≤ 2*load F V ∧ (load F V ≤ D ∨ ∃ x, V = {x}) := by
  induction U using Finset.induction_on with
  | empty => simp [load] at large; omega
  | @insert x U fresh ih =>
    by_cases heavy : D ≤ 2*freq F x
    · exact ⟨{x},by simp,by simpa [load],.inr ⟨x,rfl⟩⟩
    by_cases tail : D ≤ 2*load F U
    · obtain ⟨V,hv,h⟩ := ih tail
      exact ⟨V,hv.trans (subset_insert ..),h⟩
    have eq : load F (insert x U) = freq F x + load F U := sum_insert fresh
    exact ⟨_,Subset.refl _,large,.inl (by omega)⟩

inductive Part (r m : ℕ) (X P : Type) where
  | index (I : Built r m X P)
  | support (x : X) (ids : Finset P)

noncomputable def Part.ask (a : Engine) (i j : P) : Part r m X P → Option (List X) := by
  classical
  exact fun
    | .index I => I.query (@a.multiply) i j
    | .support x ids => some (if i ∈ ids ∧ j ∈ ids then [x] else [])

noncomputable def query (a : Engine) (i j : P) : List (Part r m X P) → Option (List X)
  | [] => some []
  | p::ps => do
    let left ← p.ask a i j
    let right ← query a i j ps
    return left ++ right

inductive Piece (a : Engine) (F : P → Finset X) (D r m : ℕ) :
    Finset X → Part r m X P → Prop where
  | index {U S I} (fits : load F U ≤ D) (ok : Budget a r m (kept F U) S I) :
      Piece a F D r m U (.index I)
  | support (x : X) (large : D < freq F x) :
      Piece a F D r m {x} (.support x (univ.filter fun i => x ∈ F i))

inductive Packed (a : Engine) (F : P → Finset X) (D r m : ℕ) :
    Finset X → List (Part r m X P) → Prop where
  | last {p U} (ok : Piece a F D r m U p) : Packed a F D r m U [p]
  | add {p ps U V} (sub : V ⊆ U) (ok : Piece a F D r m V p)
      (more : Packed a F D r m (U \ V) ps) : Packed a F D r m U (p::ps)

theorem assemble (hd : 0 < D)
    (build : ∀ U, load F U ≤ D → ∃ S, ∃ I : Built r m X P, Budget a r m (kept F U) S I)
    (U : Finset X) : ∃ ps, Packed a F D r m U ps ∧ ps.length*D ≤ 2*load F U + D := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases small : load F U ≤ D
    · obtain ⟨S,I,h⟩ := build U small
      exact ⟨[.index I],.last (.index small h),by simp⟩
    obtain ⟨V,sub,half,kind⟩ := chunk (F := F) (U := U) hd (by omega)
    have ne : V.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro empty; simp [empty,load] at half; omega)
    have part : ∃ p, Piece a F D r m V p := by
      by_cases fit : load F V ≤ D
      · obtain ⟨S,I,h⟩ := build V fit; exact ⟨_,.index fit h⟩
      obtain ⟨x,rfl⟩ := kind.resolve_left fit
      exact ⟨_,.support x (by simpa [load] using fit)⟩
    obtain ⟨p,hp⟩ := part
    obtain ⟨ps,hps,bound⟩ := ih _ (sdiff_ssubset sub ne)
    have eq : load F (U \ V) + load F V = load F U := sum_sdiff sub
    exact ⟨p::ps,.add sub hp hps,by rw [List.length_cons,Nat.succ_mul]; omega⟩

def target (F : P → Finset X) (U : Finset X) (i j : P) := (F i ∩ F j) ∩ U

omit [Fintype P] in
theorem intersect (F : P → Finset X) (U : Finset X) (i j : P) :
    kept F U i ∩ kept F U j = target F U i j := by
  ext; simp [kept,target]

theorem Piece.correct {U : Finset X} {p : Part r m X P}
    (piece : Piece a F D r m U p) (i j : P) :
    ∃ xs, p.ask a i j = some xs ∧ Reports xs (target F U i j) := by
  classical
  cases piece with
  | @index U S I _ h =>
    rw [← intersect]
    exact h.1.correct i j
  | support x _ =>
    refine ⟨_,rfl,?_⟩
    by_cases hi : x ∈ F i <;> by_cases hj : x ∈ F j <;>
      simp [Reports,target,hi,hj]

theorem Packed.correct {U : Finset X} {ps : List (Part r m X P)}
    (ok : Packed a F D r m U ps) (i j : P) :
    ∃ xs, query a i j ps = some xs ∧ Reports xs (target F U i j) := by
  induction ok with
  | last h =>
    obtain ⟨xs,hx,hr⟩ := h.correct i j
    exact ⟨xs,by simp [query,hx],hr⟩
  | @add p ps U V sub h _ ih =>
    obtain ⟨xs,hx,nx,ex⟩ := h.correct i j
    obtain ⟨ys,hy,ny,ey⟩ := ih
    refine ⟨xs++ys,by simp [query,hx,hy],List.nodup_append.mpr ⟨nx,ny,?_⟩,?_⟩
    · rintro x hx y hy rfl
      rw [← List.mem_toFinset,ex] at hx
      rw [← List.mem_toFinset,ey] at hy
      exact (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hx).2
    rw [List.toFinset_append,ex,ey]
    ext x; simp [target]
    have : x ∈ V → x ∈ U := fun h => sub h
    grind

theorem all_names {ps : List (Part r m X P)} (ok : Packed a F D r m (names F) ps) (i j : P) :
    ∃ xs, query a i j ps = some xs ∧ Reports xs (F i ∩ F j) := by
  have eq : target F (names F) i j = F i ∩ F j :=
    inter_eq_left.mpr (fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,(mem_inter.mp h).1⟩)
  rw [← eq]; exact ok.correct _ _

end Shared.Parts
