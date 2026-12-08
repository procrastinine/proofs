import Kpz.Lax.AuxRep
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The concrete auxiliary space `Aux_s = Sym^s ℂ^d`

`Aux_s` is realized as the subspace `symSub d s` of `(ℂ^d)^{⊗s} = EuclideanSpace ℂ (Fin s → Fin d)`
of vectors invariant under all permutations of the tensor factors (sec:lax: "the restriction
of `Σ_i Y^{(i)}` from `(ℂ^d)^{⊗s}` to its symmetric subspace"). With an orthonormal basis
`symBasis d s` of `symSub d s`, indexed by `SymIdx d s = Fin (dim Sym^s)`, and the isometry
`symJ d s` (columns = basis vectors), the generators are

  `G_ab = J^* (Σ_i e_ab^{(i)}) J`     (`symRep d s : GlRel (Matrix (SymIdx d s) …) d s`).

`symRep_star`: `G_ab^* = G_ba`.
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Matrix Finset

namespace Kpz.Lax

variable (d s : ℕ)

/-- `Ĝ_ab = Σ_i e_ab^{(i)}` on `(ℂ^d)^{⊗s}` (words `Fin s → Fin d`). -/
def Gfull (a b : Fin d) : Matrix (Cfg d s) (Cfg d s) ℂ := ∑ i : Fin s, loc i (eu a b)

/-- The symmetric subspace of `(ℂ^d)^{⊗s}`. -/
def symSub : Submodule ℂ (EuclideanSpace ℂ (Cfg d s)) where
  carrier := {v | ∀ (σ : Equiv.Perm (Fin s)) (w : Cfg d s), v (w ∘ σ) = v w}
  add_mem' := by
    intro v v' hv hv' σ w
    simp only [Set.mem_setOf_eq] at hv hv'
    simp only [PiLp.add_apply, hv σ w, hv' σ w]
  zero_mem' := by intro σ w; simp
  smul_mem' := by
    intro c v hv σ w
    simp only [Set.mem_setOf_eq] at hv
    simp only [PiLp.smul_apply, hv σ w]

variable {d s}

lemma loc_mulVec {r : ℕ} (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) (v : Cfg d r → ℂ)
    (w : Cfg d r) : (loc j o).mulVec v w = ∑ x, o (w j) x * v (Function.update w j x) := by
  simp only [mulVec, dotProduct, loc_apply]
  have h : ∀ u : Cfg d r, (if u = Function.update w j (u j) then o (w j) (u j) else 0) * v u
      = if u = Function.update w j (u j) then o (w j) (u j) * v u else 0 := by
    intro u; split_ifs <;> simp
  simp_rw [h]
  rw [sum_update w j (fun u x => o (w j) x * v u)]

lemma eu_loc_mulVec {r : ℕ} (j : Fin r) (a b : Fin d) (v : Cfg d r → ℂ) (w : Cfg d r) :
    (loc j (eu a b)).mulVec v w = if w j = a then v (Function.update w j b) else 0 := by
  rw [loc_mulVec]
  simp only [eu_apply]
  by_cases h : w j = a
  · rw [Finset.sum_eq_single b]
    · simp [h]
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · simp [Ne.symm h, h]

/-- For `i ≠ j` and symmetric `v`: `e_ab^{(i)} e_ce^{(j)} v = e_ae^{(i)} e_cb^{(j)} v`. -/
lemma off_diag_sym {i j : Fin s} (hij : i ≠ j) (a b c e : Fin d) {v : EuclideanSpace ℂ (Cfg d s)}
    (hv : v ∈ symSub d s) :
    (loc i (eu a b) * loc j (eu c e)).mulVec v = (loc i (eu a e) * loc j (eu c b)).mulVec v := by
  funext w
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [eu_loc_mulVec, Function.update_of_ne (Ne.symm hij)]
  split_ifs with ha hc
  · have := hv (Equiv.swap i j) (Function.update (Function.update w i b) j e)
    rw [← this]
    apply congrArg v.ofLp
    funext k
    simp only [Function.comp_apply]
    by_cases hki : k = i
    · subst hki
      rw [Equiv.swap_apply_left, Function.update_self, Function.update_of_ne hij,
        Function.update_self]
    · by_cases hkj : k = j
      · subst hkj
        rw [Equiv.swap_apply_right, Function.update_of_ne hij, Function.update_self,
          Function.update_self]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        simp [Function.update_of_ne hki, Function.update_of_ne hkj]
  · rfl
  · rfl

/-! ### Relations on the full tensor space -/

lemma loc_neg {r : ℕ} (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) : loc j (-o) = -loc j o :=
  (locL j).map_neg o

lemma sum_mulVec' {m n ι : Type*} [Fintype n] (t : Finset ι) (M : ι → Matrix m n ℂ)
    (v : n → ℂ) : (∑ i ∈ t, M i).mulVec v = ∑ i ∈ t, (M i).mulVec v := by
  funext w
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  rw [Finset.sum_comm]

variable (d s) in
lemma Gfull_comm (a b c e : Fin d) :
    Gfull d s a b * Gfull d s c e - Gfull d s c e * Gfull d s a b
      = (if b = c then Gfull d s a e else 0) - (if e = a then Gfull d s c b else 0) := by
  unfold Gfull
  have h : ∀ i j : Fin s, loc i (eu a b) * loc j (eu c e) - loc j (eu c e) * loc i (eu a b)
      = if i = j then loc i (eu a b * eu c e - eu c e * eu a b) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij; rw [loc_sub, loc_mul_loc, loc_mul_loc]
    · rw [loc_comm hij, sub_self]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, h, Finset.sum_ite_eq, Finset.mem_univ, if_true, eu_mul_eu]
  split_ifs <;> simp [loc_sub, loc_zero, loc_neg, Finset.sum_sub_distrib]

variable (d s) in
lemma Gfull_tr : ∑ a, Gfull d s a a = (s : ℂ) • (1 : Matrix (Cfg d s) (Cfg d s) ℂ) := by
  unfold Gfull
  rw [Finset.sum_comm]
  simp_rw [← loc_sum, sum_eu_diag, loc_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

variable (d s) in
lemma Gfull_star (a b : Fin d) : (Gfull d s a b)ᴴ = Gfull d s b a := by
  unfold Gfull
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_loc, conjTranspose_eu]

lemma Gfull_mem {v : EuclideanSpace ℂ (Cfg d s)} (hv : v ∈ symSub d s) (a b : Fin d) :
    (WithLp.toLp 2 ((Gfull d s a b).mulVec v)) ∈ symSub d s := by
  intro σ w
  show ((Gfull d s a b).mulVec v) (w ∘ σ) = ((Gfull d s a b).mulVec v) w
  simp only [Gfull, sum_mulVec', Finset.sum_apply, eu_loc_mulVec, Function.comp_apply]
  rw [← Equiv.sum_comp σ (fun k => if w k = a then v (Function.update w k b) else 0)]
  apply Finset.sum_congr rfl; intro i _
  congr 1
  have := hv σ (Function.update w (σ i) b)
  rw [← this, Function.update_comp_equiv, Equiv.symm_apply_apply]

/-- `e_ab^{(i)} e_ce^{(j)} - e_ae^{(i)} e_cb^{(j)}` summed over `i, j`, on symmetric vectors. -/
lemma Gfull_rank1 {v : EuclideanSpace ℂ (Cfg d s)} (hv : v ∈ symSub d s) (a b c e : Fin d) :
    (Gfull d s a b * Gfull d s c e - Gfull d s a e * Gfull d s c b).mulVec v
      = ((if b = c then Gfull d s a e else 0) - (if e = c then Gfull d s a b else 0)).mulVec v := by
  unfold Gfull
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [sum_mulVec']
  simp_rw [sum_mulVec']
  have h : ∀ i j : Fin s,
      (loc i (eu a b) * loc j (eu c e) - loc i (eu a e) * loc j (eu c b)).mulVec v
      = if i = j then (loc i ((if b = c then eu a e else 0) - (if e = c then eu a b else 0))).mulVec v
        else 0 := by
    intro i j
    by_cases hij : i = j
    · rw [if_pos hij]; subst hij
      rw [loc_mul_loc, loc_mul_loc, eu_mul_eu, eu_mul_eu, ← loc_sub]
    · rw [if_neg hij, sub_mulVec, off_diag_sym hij a b c e hv, sub_self]
  simp_rw [h, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← sum_mulVec']
  split_ifs <;> simp [loc_sub, loc_zero, loc_neg, Finset.sum_sub_distrib]

/-! ### The orthonormal basis of `Sym^s` and the generators -/

variable (d s)

/-- Index set of an orthonormal basis of `Aux_s = Sym^s ℂ^d`. -/
abbrev SymIdx := Fin (Module.finrank ℂ (symSub d s))

/-- An orthonormal basis of `Sym^s ℂ^d`. -/
def symBasis : OrthonormalBasis (SymIdx d s) ℂ (symSub d s) := stdOrthonormalBasis ℂ (symSub d s)

/-- The isometric inclusion `Sym^s ℂ^d → (ℂ^d)^{⊗s}` as a matrix (columns = basis vectors). -/
def symJ : Matrix (Cfg d s) (SymIdx d s) ℂ := fun w k => (symBasis d s k : EuclideanSpace ℂ _) w

variable {d s}

lemma symJ_col (k : SymIdx d s) :
    (fun w => symJ d s w k) = ((symBasis d s k : EuclideanSpace ℂ (Cfg d s)) : Cfg d s → ℂ) := rfl

lemma symJ_conj_mul : (symJ d s)ᴴ * symJ d s = 1 := by
  ext k l
  have := orthonormal_iff_ite.mp (symBasis d s).orthonormal k l
  rw [Submodule.coe_inner, PiLp.inner_apply] at this
  simp only [RCLike.inner_apply'] at this
  rw [Matrix.mul_apply, Matrix.one_apply, ← this]
  rfl

lemma symJ_mulVec_conj {v : EuclideanSpace ℂ (Cfg d s)} (hv : v ∈ symSub d s) :
    (symJ d s).mulVec ((symJ d s)ᴴ.mulVec v) = v := by
  have h := (symBasis d s).sum_repr' ⟨v, hv⟩
  funext w
  have h2 := congrArg (fun x : symSub d s => (x : EuclideanSpace ℂ (Cfg d s)) w) h
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  have h3 : ∀ f : SymIdx d s → EuclideanSpace ℂ (Cfg d s), (∑ k, f k) w = ∑ k, f k w :=
    fun f => by simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [h3] at h2
  rw [← h2]
  simp only [mulVec, dotProduct, conjTranspose_apply, Submodule.coe_inner, PiLp.inner_apply,
    RCLike.inner_apply', PiLp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro k _
  rw [mul_comm]
  rfl

/-- Columnwise criterion for `A * B = A' * B`. -/
lemma mul_eq_of_cols {m n k : Type*} [Fintype n] {A A' : Matrix m n ℂ} {B : Matrix n k ℂ}
    (h : ∀ l, A.mulVec (fun w => B w l) = A'.mulVec (fun w => B w l)) : A * B = A' * B := by
  ext w l
  have := congrFun (h l) w
  simpa [Matrix.mul_apply, mulVec, dotProduct] using this

lemma symJ_fix (M : Matrix (Cfg d s) (Cfg d s) ℂ)
    (hM : ∀ v ∈ symSub d s, (WithLp.toLp 2 (M.mulVec v)) ∈ symSub d s) :
    symJ d s * ((symJ d s)ᴴ * (M * symJ d s)) = M * symJ d s := by
  apply Matrix.ext
  intro w k
  let v : EuclideanSpace ℂ (Cfg d s) :=
    WithLp.toLp 2 (M.mulVec (fun u => symJ d s u k))
  have hv : v ∈ symSub d s := by
    dsimp only [v]
    rw [symJ_col]
    exact hM _ (symBasis d s k).2
  have eq := congrFun (symJ_mulVec_conj (v := v) hv) w
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, WithLp.ofLp_toLp] using eq

/-- The generators `G_ab = J^* Ĝ_ab J` of `gl(d)` on `Sym^s ℂ^d` (sec:lax). -/
def symG (a b : Fin d) : Matrix (SymIdx d s) (SymIdx d s) ℂ :=
  (symJ d s)ᴴ * Gfull d s a b * symJ d s

lemma symG_mul (a b c e : Fin d) :
    symG (s := s) a b * symG c e = (symJ d s)ᴴ * (Gfull d s a b * Gfull d s c e) * symJ d s := by
  unfold symG
  calc (symJ d s)ᴴ * Gfull d s a b * symJ d s * ((symJ d s)ᴴ * Gfull d s c e * symJ d s)
      = (symJ d s)ᴴ * Gfull d s a b * (symJ d s * ((symJ d s)ᴴ * (Gfull d s c e * symJ d s))) := by
        simp only [Matrix.mul_assoc]
    _ = (symJ d s)ᴴ * Gfull d s a b * (Gfull d s c e * symJ d s) := by
        rw [symJ_fix _ (fun v hv => Gfull_mem hv c e)]
    _ = _ := by simp only [Matrix.mul_assoc]

variable (d s) in
/-- `Aux_s = Sym^s ℂ^d` with its generators `G_ab`: an instance of `GlRel`. -/
def symRep : GlRel (Matrix (SymIdx d s) (SymIdx d s) ℂ) d s where
  g := symG
  comm a b c e := by
    rw [symG_mul, symG_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, Gfull_comm]
    split_ifs <;> simp [symG, Matrix.mul_sub, Matrix.sub_mul]
  rank1 a b c e := by
    have hcol := mul_eq_of_cols (B := symJ d s)
      (A := Gfull d s a b * Gfull d s c e - Gfull d s a e * Gfull d s c b)
      (A' := (if b = c then Gfull d s a e else 0) - (if e = c then Gfull d s a b else 0))
      (fun l => by rw [symJ_col]; exact Gfull_rank1 (symBasis d s l).2 a b c e)
    rw [symG_mul, symG_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_assoc, hcol]
    split_ifs <;> simp [symG, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  tr := by
    unfold symG
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, Gfull_tr, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, symJ_conj_mul]

lemma symRep_g (a b : Fin d) : (symRep d s).g a b = symG a b := rfl

/-- `G_ab^* = G_ba`. -/
lemma symRep_star (a b : Fin d) : ((symRep d s).g a b)ᴴ = (symRep d s).g b a := by
  simp only [symRep_g, symG, conjTranspose_mul, conjTranspose_conjTranspose, Gfull_star,
    Matrix.mul_assoc]

instance [NeZero d] : Nonempty (SymIdx d s) := by
  have : 0 < Module.finrank ℂ (symSub d s) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨WithLp.toLp 2 (fun _ : Cfg d s => (1 : ℂ)), fun σ w => rfl⟩, ?_⟩
    intro h
    have := congrArg (fun x : symSub d s => (x : EuclideanSpace ℂ (Cfg d s)) (fun _ => (0 : Fin d))) h
    · simp at this
  exact Fin.pos_iff_nonempty.mp this

end Kpz.Lax
