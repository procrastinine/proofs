import Kpz.LaxFamily.WedgeSutherland

/-!
# (R6) for exterior-power sites

The reality part of the proof of thm:wedge: in the occupation basis of `Sym^s ℂ^d`
and the basis `e_I` of `V = ∧^a ℂ^d`, the matrices of `G_pq` and `e^∧_pq` are real, so `Z_s` is
real up to the conjugation `V_s` of `Sym^s` (as for the permutation chain, `Kpz.LaxFamily.symV`);
`X_VV` is real, hence so are its spectral projections and `h^{(a)}`; the diagonal torus acts on
`e_I` by the characters `z ↦ Π_{i ∈ I} z_i`, which are pairwise distinct.

* `spP_map_star`: the spectral projections of a real matrix with real eigenvalues are real.
* `wedge_act`: `π_V(y) = Σ_pq y_pq e^∧_pq` for `y = D(y)` (the site representation is induced
  from the defining one).
* `wedge_R6`: (R6) with `u = 1`, `H_k = e_kk - 1/d` and `V_s = J^* J̄`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax Polynomial
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.Rows.Finite

/-! ### Real spectral projections -/

section RealSpec

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma map_star_mul' (M M' : Matrix m m ℂ) : (M * M').map star = M.map star * M'.map star := by
  ext i j; simp [Matrix.mul_apply, star_sum]

lemma map_star_smul' (c : ℂ) (M : Matrix m m ℂ) : (c • M).map star = star c • M.map star := by
  ext i j; simp

lemma map_star_sub' (M M' : Matrix m m ℂ) : (M - M').map star = M.map star - M'.map star := by
  ext i j; simp

lemma map_star_sum' {ι : Type*} (t : Finset ι) (M : ι → Matrix m m ℂ) :
    (∑ i ∈ t, M i).map star = ∑ i ∈ t, (M i).map star := by
  ext i j; simp [Matrix.sum_apply, star_sum]

/-- The spectral projections of a real matrix with real eigenvalues are real. -/
lemma spP_map_star {S : Finset ℕ} {θ : ℕ → ℂ} {Y : Matrix m m ℂ} (hS : Spec S θ Y)
    (hθ : ∀ j ∈ S, star (θ j) = θ j) (hY : Y.map star = Y) {j : ℕ} (hj : j ∈ S) :
    (spP S θ Y j).map star = spP S θ Y j := by
  set P := spP S θ Y
  have hQY : ∀ l ∈ S, Y * (P l).map star = θ l • (P l).map star := by
    intro l hl
    have h := congrArg (Matrix.map · star) (hS.eig hl)
    simp only [map_star_mul', map_star_smul', hY, hθ l hl] at h
    exact h
  have hYQ : ∀ l ∈ S, (P l).map star * Y = θ l • (P l).map star := by
    intro l hl
    have h := congrArg (Matrix.map · star) (hS.eig' hl)
    simp only [map_star_mul', map_star_smul', hY, hθ l hl] at h
    exact h
  have hQsum : ∑ l ∈ S, (P l).map star = 1 := by
    rw [← map_star_sum', hS.sum]; exact Matrix.map_one _ (star_zero _) (star_one _)
  have kill : ∀ {A B : Matrix m m ℂ} {x y : ℂ}, x ≠ y → A * Y = x • A → Y * B = y • B →
      A * B = 0 := by
    intro A B x y hxy hA hB
    have h1 : A * Y * B = x • (A * B) := by rw [hA, Matrix.smul_mul]
    have h2 : A * Y * B = y • (A * B) := by rw [Matrix.mul_assoc, hB, Matrix.mul_smul]
    have h3 : (x - y) • (A * B) = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd (sub_eq_zero.mp h) hxy
    · exact h
  have e1 : P j = P j * (P j).map star := by
    calc P j = P j * ∑ l ∈ S, (P l).map star := by rw [hQsum, Matrix.mul_one]
      _ = ∑ l ∈ S, P j * (P l).map star := Matrix.mul_sum _ _ _
      _ = P j * (P j).map star := by
          rw [Finset.sum_eq_single j]
          · intro l hl hlj
            exact kill (fun h => hlj (hS.inj hl hj h.symm)) (hS.eig' hj) (hQY l hl)
          · intro h; exact absurd hj h
  have e2 : (P j).map star = P j * (P j).map star := by
    calc (P j).map star = (∑ l ∈ S, P l) * (P j).map star := by rw [hS.sum, Matrix.one_mul]
      _ = ∑ l ∈ S, P l * (P j).map star := Matrix.sum_mul _ _ _
      _ = P j * (P j).map star := by
          rw [Finset.sum_eq_single j]
          · intro l hl hlj
            exact kill (fun h => hlj (hS.inj hl hj h)) (hS.eig' hl) (hQY j hj)
          · intro h; exact absurd hj h
  rw [e2, ← e1]

end RealSpec

/-! ### Reality of `X_VV` and `h^{(a)}` -/

section Bond

variable {n d a : ℕ} (w : Fin n ≃ WIdx d a)

lemma wedgeXX_map_star : (wedgeXX w).map star = wedgeXX w := by
  unfold wedgeXX
  rw [map_star_sum']
  simp_rw [map_star_sum', kron_map_star, wedgeE_map_star]

lemma wedgeBond_map_star (had : a ≤ d) : (wedgeBond w).map star = wedgeBond w := by
  rw [wedgeBond_eq, map_star_sum']
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_star_smul', spP_map_star (wedge_spec w had) (fun i _ => by simp [wedgeNodes])
    (wedgeXX_map_star w) hj]
  congr 1; simp [wedgeEta]

end Bond

/-! ### The site representation and the torus -/

section Torus

variable {N n d a : ℕ} {S : Setting N n} (D : Rep S.𝔤 (Fin d)) (w : Fin n ≃ WIdx d a)

lemma wedgeOf_add (M M' : Matrix (Fin d) (Fin d) ℂ) :
    wedgeOf w (M + M') = wedgeOf w M + wedgeOf w M' := by
  unfold wedgeOf
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma wedgeOf_smul (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    wedgeOf w (c • M) = c • wedgeOf w M := by
  unfold wedgeOf
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

lemma wedgeOf_sum {ι : Type*} (t : Finset ι) (M : ι → Matrix (Fin d) (Fin d) ℂ) :
    wedgeOf w (∑ i ∈ t, M i) = ∑ i ∈ t, wedgeOf w (M i) := by
  unfold wedgeOf
  simp only [Matrix.sum_apply, Finset.sum_smul]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

lemma wedgeOf_single (k : Fin d) : wedgeOf w (Matrix.single k k 1) = wedgeE w k k := by
  unfold wedgeOf
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro q _ hq; simp [Matrix.single_apply, Ne.symm hq]
    · simp
  · intro p _ hp; refine Finset.sum_eq_zero fun q _ => ?_; simp [Matrix.single_apply, Ne.symm hp]
  · simp

lemma wedgeOf_one : wedgeOf w (1 : Matrix (Fin d) (Fin d) ℂ) = (a : ℂ) • 1 := by
  unfold wedgeOf
  rw [← wedgeE_tr w]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [Matrix.one_apply, Ne.symm hq]
  · simp

/-- `π_V(y) = Σ_pq D(y)_pq e^∧_pq`. -/
lemma wedge_act (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (y : Fin N → ℝ) :
    S.V.act y = wedgeOf w (D.act y) := by
  unfold Rep.act
  rw [wedgeOf_sum]
  simp_rw [hV, wedgeOf_smul]

/-- `e^∧_kk` is diagonal, with entry `1` on the `e_I` with `k ∈ I`. -/
lemma wedgeE_diag_apply (k : Fin d) (x x' : Fin n) :
    wedgeE w k k x x' = if x = x' ∧ k ∈ (w x).1 then 1 else 0 := by
  unfold wedgeE
  rw [of_apply]
  change (fockCAR d).e k k (w x).1 (w x').1 = _
  rw [fockCAR_e_apply]
  by_cases hxx : x = x'
  · subst hxx
    by_cases hk : k ∈ (w x).1
    · simp [hk, jsg_mul_self]
    · simp [hk]
  · have hne : (w x).1 ≠ (w x').1 := fun h => hxx (w.injective (Subtype.ext h))
    rw [if_neg, if_neg (fun h => hxx h.1)]
    rintro ⟨h1, h2, h3⟩
    apply hne
    rw [← Finset.insert_erase h2, ← Finset.insert_erase h1, h3]

lemma wedge_act_torus (hd : 2 ≤ d) (hD : IsDefiningRep D)
    (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (k : Fin d) :
    S.V.act (torusH (fundSetting S.𝔤 D hd) k) = wedgeE w k k - ((a : ℂ) / d) • 1 := by
  rw [wedge_act D w hV]
  have h := act_torusH (fund_isDefiningSU hd hD) k
  change D.act _ = _ at h
  rw [h, sub_eq_add_neg, wedgeOf_add, ← neg_smul, wedgeOf_smul, wedgeOf_single, wedgeOf_one,
    smul_smul, show (-(1 / (d : ℂ)) * a) = -((a : ℂ) / d) by ring, neg_smul, ← sub_eq_add_neg]

/-- A real diagonal charge lies in the span of the torus elements `e_kk - 1/d` (as in the
proof of `perm_R6`). -/
lemma mem_span_torusH {S' : Setting N d} (hS' : IsDefiningSU S') (hN : 0 < N) (y : Fin N → ℝ)
    (hy : ∀ x x', x ≠ x' → S'.V.act y x x' = 0) :
    y ∈ Submodule.span ℝ (Set.range (torusH S')) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun k => (S'.V.act y k k).re, ?_⟩
  apply act_injective hN hS'
  have hlin : ∀ (c : Fin d → ℝ), S'.V.act (∑ k, c k • torusH S' k)
      = ∑ k, (c k : ℂ) • S'.V.act (torusH S' k) := by
    intro c
    unfold Rep.act
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  rw [hlin]
  simp_rw [act_torusH hS', smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
  have htr : ∑ k, ((S'.V.act y k k).re : ℂ) = 0 := by
    simp_rw [diag_real _ (S'.V.act_herm y)]
    exact S'.V.trace_act y
  rw [← Finset.sum_mul, htr, zero_mul, zero_smul, sub_zero]
  ext x x'
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hxx : x = x'
  · subst hxx
    rw [Finset.sum_eq_single x]
    · simp [diag_real _ (S'.V.act_herm y)]
    · intro k _ hk; simp [hk]
    · simp
  · rw [hy x x' hxx]
    apply Finset.sum_eq_zero; intro k _
    simp; intro h1 h2; exact absurd (h1.symm.trans h2) hxx

end Torus

/-! ### `Z_s` -/

section ZReal

variable {d s : ℕ}

/-- `V_s Ḡ_pq V_s^* = G_pq`. -/
lemma symV_conj_G (p q : Fin d) :
    symV d s * ((symRep d s).g p q).map star * (symV d s)ᴴ = (symRep d s).g p q := by
  have hG : ((symRep d s).g p q).map star
      = ((symJ d s).map star)ᴴ * Gfull d s p q * (symJ d s).map star := by
    change (symG p q).map star = _
    unfold symG
    change ((symJ d s)ᴴ * Gfull d s p q * symJ d s).map (starRingEnd ℂ) = _
    rw [Matrix.map_mul, Matrix.map_mul]
    change ((symJ d s)ᴴ).map star * (Gfull d s p q).map star * (symJ d s).map star = _
    rw [Gfull_map_star, conjTranspose_map_star]
  have h1 : symV d s * ((symJ d s).map star)ᴴ = (symJ d s)ᴴ := by
    rw [← conjTranspose_conjTranspose (symV d s), ← conjTranspose_mul, symJbar_mul_symV_conj]
  rw [hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ _ (symV d s)ᴴ,
    symJbar_mul_symV_conj]
  rfl

end ZReal

/-! ### (R6) -/

section R6

variable {N n d a : ℕ} {S : Setting N n} (D : Rep S.𝔤 (Fin d)) (hd : 2 ≤ d)
  (hD : IsDefiningRep D) (w : Fin n ≃ WIdx d a)

lemma wedgeZ_conj (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (s : ℕ) :
    (symV d s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((wedgeData D hd hD a).Z s).map star
      * (symV d s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = (wedgeData D hd hD a).Z s := by
  have hU : (symV d s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
      * (symV d s ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, symV_mul_conj,
      Matrix.mul_one, one_kronecker_one]
  rw [wedgeData_Z D hd hD w hV, wXgl_eq]
  have hmap : (∑ p, ∑ q, (symRep d s).g p q ⊗ₖ wedgeE w q p - (((s : ℂ) - a) / 2) • 1).map star
      = ∑ p, ∑ q, ((symRep d s).g p q).map star ⊗ₖ wedgeE w q p
        - (((s : ℂ) - a) / 2) • 1 := by
    rw [map_star_sub', map_star_sum']
    simp_rw [map_star_sum', kron_map_star, wedgeE_map_star]
    rw [map_star_smul', one_map_star]
    congr 2
    simp
  rw [hmap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  congr 1
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, symV_conj_G]

/-- (R6) for exterior-power sites and a real diagonal charge (proof of thm:wedge). -/
theorem wedge_R6 (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (hh : S.h = wedgeBond w)
    (had : a ≤ d) (y : Fin N → ℝ) (hy : ∀ x x', x ≠ x' → D.act y x x' = 0) :
    (wedgeData D hd hD a).R6 y := by
  have hN : 0 < N := wedge_N_pos D hd hD
  refine ⟨1, by simp, d, torusH (fundSetting S.𝔤 D hd), ?_, ?_, ?_,
    mem_span_torusH (fund_isDefiningSU hd hD) hN y hy, ?_⟩
  · intro i i'
    rw [one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hh]
    have h := congrFun (congrFun (wedgeBond_map_star w had) i) i'
    rw [Matrix.map_apply] at h
    exact Complex.conj_eq_iff_im.mp h
  · intro k x x' hxx
    rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, wedge_act_torus D w hd hD hV,
      Matrix.sub_apply, wedgeE_diag_apply, if_neg (fun h => hxx h.1), Matrix.smul_apply,
      Matrix.one_apply, if_neg hxx]
    simp
  · intro x x' hxx
    apply w.injective
    apply Subtype.ext
    ext k
    have h := hxx k
    simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, wedge_act_torus D w hd hD hV,
      Matrix.sub_apply, wedgeE_diag_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      true_and, smul_eq_mul, sub_left_inj] at h
    by_cases h1 : k ∈ (w x).1 <;> by_cases h2 : k ∈ (w x').1 <;> simp_all
  · intro s _
    refine ⟨symV d s, symV_mul_conj, symV_transpose, ?_⟩
    rw [conjTranspose_one, Matrix.one_mul, one_map_star]
    exact wedgeZ_conj D hd hD w hV s

end R6

end Kpz.LaxFamily
