import Kpz.Mixture.PrincipalAlternant
import Kpz.Experiment.ChargeLawExp
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The class function `Ψ(g) = τ(W^* g_A W g_A^*)`

Proof of thm:mixture, first step.  For a unitary `W` on `(ℂ^d)^{⊗L}` commuting
with `g^{⊗L}`, `g ∈ SU(d)`, and a set `A` of sites, `π(g) X = g_A X g_A^*`, `g_A = g^{⊗A} ⊗ 1`, is
a unitary representation of the unitary group `U(d)` on the matrices with `⟨X, Y⟩ = Tr(X^* Y)`,
and `Ψ(g) = ⟨W, π(g) W⟩` is a class function on `U(d)`.  (The manuscript works with `SU(d)`;
`W` also commutes with `h^{⊗L}` for every unitary `h`, by `Kpz.Mixture.unitary_invariant`, and
the larger group is the one for which the highest-weight theory is used later.)

* `conjRep A g`: the matrix `g_A ⊗ \bar g_A` of `π(g)` in the coordinates `X ↦ (X_{σσ'})`;
  `conjRep_one`, `conjRep_mul`, `conjRep_unitary`, `continuous_conjRep`.
* `vecOf_dot`: `⟨W, π(g) W⟩ = Tr(W^* g_A W g_A^*)`.
* `trace_class`: `Ψ(h g h^{-1}) = Ψ(g)` for unitary `h`.
* `conjRep_prinPoint`: for `g = ζ e^{-iθq}`, `|ζ| = 1`, `Ψ(g)` is `E e^{iθJ}`, up to
  the normalization of the trace.
-/
noncomputable section
open Matrix Finset MeasureTheory
open scoped Kronecker
namespace Kpz.Mixture

open Kpz.CurrentBound
open Kpz.Lax Kpz.Experiment

variable {d L : ℕ}

/-! ### `g ↦ g_A = g^{⊗A} ⊗ 1` -/

lemma tpS_one (A : Finset (Fin L)) :
    (tpS A (1 : Matrix (Fin d) (Fin d) ℂ) : Matrix (Cfg d L) (Cfg d L) ℂ) = 1 := by
  unfold tpS
  simp only [ite_self]
  exact tpv_one

lemma tpS_mul (A : Finset (Fin L)) (g h : Matrix (Fin d) (Fin d) ℂ) :
    (tpS A g : Matrix (Cfg d L) (Cfg d L) ℂ) * tpS A h = tpS A (g * h) := by
  unfold tpS
  rw [tpv_mul]
  congr 1
  funext i
  split_ifs <;> simp

lemma tpS_conjTranspose (A : Finset (Fin L)) (g : Matrix (Fin d) (Fin d) ℂ) :
    (tpS A g : Matrix (Cfg d L) (Cfg d L) ℂ)ᴴ = tpS A gᴴ := by
  unfold tpS
  rw [tpv_conjTranspose]
  congr 1
  funext i
  split_ifs <;> simp

/-- Operators on `A` commute with operators on the complement. -/
lemma tpS_comm_compl (A : Finset (Fin L)) (g h : Matrix (Fin d) (Fin d) ℂ) :
    (tpS Aᶜ h : Matrix (Cfg d L) (Cfg d L) ℂ) * tpS A g = tpS A g * tpS Aᶜ h := by
  unfold tpS
  rw [tpv_mul, tpv_mul]
  congr 1
  funext i
  by_cases hi : i ∈ A <;> simp [hi]

lemma tpv_diag {m : ℕ} (f : Fin m → Fin d → ℂ) :
    tpv (fun i => diagonal (f i)) = diagonal fun σ : Cfg d m => ∏ i, f i (σ i) := by
  ext σ σ'
  rw [diagonal_apply]
  unfold tpv
  by_cases h : σ = σ'
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

lemma tpS_diagonal (A : Finset (Fin L)) (z : Fin d → ℂ) :
    (tpS A (diagonal z) : Matrix (Cfg d L) (Cfg d L) ℂ) =
      diagonal fun σ => ∏ i ∈ A, z (σ i) := by
  have e : (fun i : Fin L => if i ∈ A then diagonal z else (1 : Matrix (Fin d) (Fin d) ℂ)) =
      fun i => diagonal (if i ∈ A then z else fun _ => 1) := by
    funext i
    split_ifs
    · rfl
    · exact diagonal_one.symm
  unfold tpS
  rw [e, tpv_diag]
  congr 1
  funext σ
  have e2 : ∀ i : Fin L,
      (if i ∈ A then z else fun _ => 1) (σ i) = if i ∈ A then z (σ i) else 1 := by
    intro i
    split_ifs <;> rfl
  simp only [e2]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-! ### The representation `π(g) X = g_A X g_A^*` -/

/-- The matrix `g_A ⊗ \bar g_A` of `π(g) : X ↦ g_A X g_A^*` in the coordinates
`X ↦ (X_{σσ'})`. -/
def conjRep (A : Finset (Fin L)) (g : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Cfg d L × Cfg d L) (Cfg d L × Cfg d L) ℂ :=
  tpS A g ⊗ₖ (tpS A g).map (starRingEnd ℂ)

/-- The coordinates of a matrix. -/
def vecOf (W : Matrix (Cfg d L) (Cfg d L) ℂ) : Cfg d L × Cfg d L → ℂ := fun p => W p.1 p.2

lemma conjRep_one (A : Finset (Fin L)) : conjRep A (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rw [conjRep, tpS_one, Matrix.map_one _ (map_zero _) (map_one _), one_kronecker_one]

lemma conjRep_mul (A : Finset (Fin L)) (g h : Matrix (Fin d) (Fin d) ℂ) :
    conjRep A (g * h) = conjRep A g * conjRep A h := by
  rw [conjRep, conjRep, conjRep, ← tpS_mul, Matrix.map_mul, mul_kronecker_mul]

lemma conjRep_unitary (A : Finset (Fin L)) {g : Matrix (Fin d) (Fin d) ℂ} (hg : g * gᴴ = 1) :
    conjRep A g * (conjRep A g)ᴴ = 1 := by
  have h1 : (tpS A g : Matrix (Cfg d L) (Cfg d L) ℂ) * (tpS A g)ᴴ = 1 := by
    rw [tpS_conjTranspose, tpS_mul, hg, tpS_one]
  rw [conjRep, conjTranspose_kronecker, ← mul_kronecker_mul, h1,
    ← conjTranspose_map (starRingEnd ℂ) (fun x => by simp), ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _), one_kronecker_one]

lemma continuous_conjRep (A : Finset (Fin L)) :
    Continuous (conjRep (d := d) (L := L) A) := by
  have h1 : Continuous fun g : Matrix (Fin d) (Fin d) ℂ =>
      (tpS A g : Matrix (Cfg d L) (Cfg d L) ℂ) := by
    refine continuous_matrix fun σ τ => ?_
    unfold tpS tpv
    refine continuous_finsetProd _ fun i _ => ?_
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      exact continuous_id.matrix_elem _ _
    · simp only [hi, ↓reduceIte]
      exact continuous_const
  refine continuous_matrix fun p q => ?_
  simp only [conjRep, kroneckerMap_apply, map_apply]
  exact (h1.matrix_elem _ _).mul (Complex.continuous_conj.comp (h1.matrix_elem _ _))

/-- `⟨W, π(g) W⟩ = Tr(W^* g_A W g_A^*)`. -/
lemma vecOf_dot (G W : Matrix (Cfg d L) (Cfg d L) ℂ) :
    star (vecOf W) ⬝ᵥ ((G ⊗ₖ G.map (starRingEnd ℂ)) *ᵥ vecOf W) =
      trace (Wᴴ * (G * W * Gᴴ)) := by
  have hR : trace (Wᴴ * (G * W * Gᴴ)) = ∑ σ', ∑ σ, star (W σ σ') *
      ∑ τ', (∑ τ, G σ τ * W τ τ') * star (G σ' τ') := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hL : star (vecOf W) ⬝ᵥ ((G ⊗ₖ G.map (starRingEnd ℂ)) *ᵥ vecOf W) =
      ∑ σ, ∑ σ', star (W σ σ') * ∑ τ, ∑ τ', G σ τ * (starRingEnd ℂ) (G σ' τ') * W τ τ' := by
    simp only [dotProduct, mulVec, vecOf, Pi.star_apply, kroneckerMap_apply, map_apply,
      Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [starRingEnd_apply]
  ring

/-! ### The class-function property -/

lemma SUInvariant.conjTranspose {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W) :
    SUInvariant Wᴴ := by
  intro g hg hdet
  have hg' : gᴴ * gᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.1 hg
  have hdet' : gᴴ.det = 1 := by rw [det_conjTranspose, hdet, star_one]
  have h := congrArg Matrix.conjTranspose (hW gᴴ hg' hdet')
  rw [conjTranspose_mul, conjTranspose_mul, tp_conjTranspose, conjTranspose_conjTranspose] at h
  exact h.symm

variable [NeZero d]

/-- `h_A^{-1} W h_A = h_B W h_B^{-1}`, `B` the complement of `A`, for unitary `h` (proof of
thm:mixture). -/
lemma conj_block {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W) (A : Finset (Fin L))
    {h : Matrix (Fin d) (Fin d) ℂ} (hh : h * hᴴ = 1) :
    (tpS A h)ᴴ * W * tpS A h = tpS Aᶜ h * W * (tpS Aᶜ h)ᴴ := by
  have hc := unitary_invariant hW hh
  rw [tp_eq_tpS_mul A h] at hc
  have u1 : (tpS A h : Matrix (Cfg d L) (Cfg d L) ℂ)ᴴ * tpS A h = 1 := by
    rw [tpS_conjTranspose, tpS_mul, mul_eq_one_comm.1 hh, tpS_one]
  have u2 : (tpS Aᶜ h : Matrix (Cfg d L) (Cfg d L) ℂ) * (tpS Aᶜ h)ᴴ = 1 := by
    rw [tpS_conjTranspose, tpS_mul, hh, tpS_one]
  calc (tpS A h)ᴴ * W * tpS A h
      = (tpS A h)ᴴ * (W * (tpS A h * tpS Aᶜ h)) * (tpS Aᶜ h)ᴴ := by
        simp only [mul_assoc]
        rw [u2, mul_one]
    _ = (tpS A h)ᴴ * (tpS A h * tpS Aᶜ h * W) * (tpS Aᶜ h)ᴴ := by rw [hc]
    _ = ((tpS A h)ᴴ * tpS A h) * tpS Aᶜ h * W * (tpS Aᶜ h)ᴴ := by simp only [mul_assoc]
    _ = _ := by rw [u1, one_mul]

lemma trace_conj_aux {n : Type*} [Fintype n] [DecidableEq n] (W H H' G : Matrix n n ℂ)
    (k1 : Hᴴ * W * H = H' * W * H'ᴴ) (k2 : Hᴴ * Wᴴ * H = H' * Wᴴ * H'ᴴ) (u3 : H'ᴴ * H' = 1)
    (c1 : H'ᴴ * G = G * H'ᴴ) (c2 : H'ᴴ * Gᴴ = Gᴴ * H'ᴴ) :
    trace (Wᴴ * (H * G * Hᴴ * W * (H * G * Hᴴ)ᴴ)) = trace (Wᴴ * (G * W * Gᴴ)) := by
  have e2 : (H * G * Hᴴ)ᴴ = H * Gᴴ * Hᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  rw [e2]
  calc trace (Wᴴ * (H * G * Hᴴ * W * (H * Gᴴ * Hᴴ)))
      = trace ((Wᴴ * H) * (G * (Hᴴ * W * H) * Gᴴ * Hᴴ)) := by simp only [mul_assoc]
    _ = trace ((G * (Hᴴ * W * H) * Gᴴ) * (Hᴴ * Wᴴ * H)) := by
        rw [trace_mul_comm]
        simp only [mul_assoc]
    _ = trace ((H' * Wᴴ * H'ᴴ) * (G * (H' * W * H'ᴴ) * Gᴴ)) := by rw [trace_mul_comm, k1, k2]
    _ = trace (H' * (Wᴴ * (G * W * Gᴴ)) * H'ᴴ) := by
        congr 1
        calc H' * Wᴴ * H'ᴴ * (G * (H' * W * H'ᴴ) * Gᴴ)
            = H' * Wᴴ * (H'ᴴ * G) * H' * W * (H'ᴴ * Gᴴ) := by simp only [mul_assoc]
          _ = H' * Wᴴ * (G * H'ᴴ) * H' * W * (Gᴴ * H'ᴴ) := by rw [c1, c2]
          _ = H' * Wᴴ * G * (H'ᴴ * H') * W * Gᴴ * H'ᴴ := by simp only [mul_assoc]
          _ = _ := by
            rw [u3, mul_one]
            simp only [mul_assoc]
    _ = trace (Wᴴ * (G * W * Gᴴ)) := by rw [trace_mul_comm, ← mul_assoc, u3, one_mul]

/-- **`Ψ` is a class function** (proof of thm:mixture): `Ψ(h g h^{-1}) = Ψ(g)` for unitary `h`. -/
theorem trace_class {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hW : SUInvariant W) (A : Finset (Fin L))
    (g : Matrix (Fin d) (Fin d) ℂ) {h : Matrix (Fin d) (Fin d) ℂ} (hh : h * hᴴ = 1) :
    trace (Wᴴ * (tpS A (h * g * hᴴ) * W * (tpS A (h * g * hᴴ))ᴴ)) =
      trace (Wᴴ * (tpS A g * W * (tpS A g)ᴴ)) := by
  have e1 : (tpS A (h * g * hᴴ) : Matrix (Cfg d L) (Cfg d L) ℂ) =
      tpS A h * tpS A g * (tpS A h)ᴴ := by
    rw [tpS_conjTranspose, tpS_mul, tpS_mul]
  have u3 : (tpS Aᶜ h : Matrix (Cfg d L) (Cfg d L) ℂ)ᴴ * tpS Aᶜ h = 1 := by
    rw [tpS_conjTranspose, tpS_mul, mul_eq_one_comm.1 hh, tpS_one]
  rw [e1]
  refine trace_conj_aux W (tpS A h) (tpS Aᶜ h) (tpS A g) (conj_block hW A hh)
    (conj_block hW.conjTranspose A hh) u3 ?_ ?_
  · rw [tpS_conjTranspose]
    exact tpS_comm_compl A g hᴴ
  · rw [tpS_conjTranspose, tpS_conjTranspose]
    exact tpS_comm_compl A gᴴ hᴴ

/-! ### The torus: `Ψ(ζ e^{-iθq})` is the characteristic function of the transfer -/

lemma sum_prinSpin : ∑ a : Fin d, prinSpin d a = 0 := by
  have e : ∑ a : Fin d, prinSpin d (Fin.revPerm a) = ∑ a : Fin d, prinSpin d a :=
    Equiv.sum_comp Fin.revPerm _
  simp only [Fin.revPerm_apply, prinSpin_rev, Finset.sum_neg_distrib] at e
  linarith

omit [NeZero d] in
lemma prinPoint_norm {ζ : ℂ} (hζ : ‖ζ‖ = 1) (θ : ℝ) (i : Fin d) : ‖prinPoint d ζ θ i‖ = 1 := by
  rw [prinPoint, norm_mul, hζ, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

lemma prinPoint_prod {ζ : ℂ} (hζ : ζ ^ d = 1) (θ : ℝ) : ∏ i, prinPoint d ζ θ i = 1 := by
  have h0 : ∑ i : Fin d, -((θ * prinSpin d i : ℝ) : ℂ) * Complex.I = 0 := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum,
      sum_prinSpin]
    simp
  simp only [prinPoint]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hζ, one_mul,
    ← Complex.exp_sum, h0, Complex.exp_zero]

omit [NeZero d] in
lemma prod_prinPoint (A : Finset (Fin L)) (ζ : ℂ) (θ : ℝ) (σ : Cfg d L) :
    ∏ i ∈ A, prinPoint d ζ θ (σ i) =
      ζ ^ A.card * Complex.exp (-((θ * prinZ A σ : ℝ) : ℂ) * Complex.I) := by
  simp only [prinPoint]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_sum]
  congr 2
  rw [← Finset.sum_mul, prinZ, Finset.mul_sum]
  push_cast
  rw [Finset.sum_neg_distrib]

/-- `⟨W, π(ζ e^{-iθq}) W⟩ = Tr(1) · E e^{iθJ}` for `|ζ| = 1` (proof of thm:mixture). -/
theorem conjRep_prinPoint (W : Matrix (Cfg d L) (Cfg d L) ℂ) (A : Finset (Fin L)) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) (θ : ℝ) :
    star (vecOf W) ⬝ᵥ (conjRep A (diagonal (prinPoint d ζ θ)) *ᵥ vecOf W) =
      Fintype.card (Cfg d L) * charFun (twoLaw W (prinZ A)) θ := by
  have hcard : (Fintype.card (Cfg d L) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hcexp := twoLaw_cexp W (prinZ A) ((θ : ℂ) * Complex.I)
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Cfg d L) (Cfg d L) ℂ, E = diagonal fun x =>
      Complex.exp ((θ : ℂ) * Complex.I * prinZ A x) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Cfg d L) (Cfg d L) ℂ, F = diagonal fun x =>
      Complex.exp (-((θ : ℂ) * Complex.I * prinZ A x)) := ⟨_, rfl⟩
  rw [← hE, ← hF] at hcexp
  have hD : (diagonal fun σ : Cfg d L =>
      ζ ^ A.card * Complex.exp (-((θ * prinZ A σ : ℝ) : ℂ) * Complex.I)) = ζ ^ A.card • F := by
    rw [hF, ← diagonal_smul]
    congr 1
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 2
    push_cast
    ring
  have hFE : Fᴴ = E := by
    rw [hF, hE, diagonal_conjTranspose]
    congr 1
    funext σ
    simp only [Pi.star_apply]
    rw [← starRingEnd_apply, ← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hζ2 : ζ ^ A.card * star (ζ ^ A.card) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hζ]
    simp
  have hint : charFun (twoLaw W (prinZ A)) θ =
      ∫ j : ℝ, Complex.exp ((θ : ℂ) * Complex.I * j) ∂twoLaw W (prinZ A) := by
    rw [charFun_apply_real]
    refine integral_congr_ae (.of_forall fun j => ?_)
    simp only
    congr 1
    ring
  rw [conjRep, vecOf_dot, tpS_diagonal]
  simp only [prod_prinPoint]
  rw [hD, hint, hcexp, conjTranspose_smul, hFE, mul_div_cancel₀ _ hcard]
  calc trace (Wᴴ * (ζ ^ A.card • F * W * star (ζ ^ A.card) • E))
      = (ζ ^ A.card * star (ζ ^ A.card)) * trace ((Wᴴ * F * W) * E) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_assoc]
        ring
    _ = trace (E * Wᴴ * F * W) := by
        rw [hζ2, one_mul, trace_mul_comm]
        simp only [mul_assoc]

end Kpz.Mixture
