import Kpz.Noise.Ring
import Kpz.Noise.Abstract

/-! The gradient form of the generator (eq:noise-grad).

With `U_j X = P_{j,j+1} X P_{j,j+1}`, the gradient `(∇X)_j = (1 - U_j) X / √2` maps operators to
families of operators indexed by the bonds, and `(T u)_j = i a P_{j,j+1} u_j` is skew-adjoint
with `T² = -a²`. For `a = J/r` the generator of eq:noise-gen is `𝓛 = -r ∇*(1 - T)∇`. As a
consequence `w - 𝓛` is injective, hence bijective, for every `w > 0` and `r ≥ 0`. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

open HilbertSchmidt

variable {d L : ℕ}

theorem bondSwap_mul_self (j : Fin L) : (bondSwap j : Op d L) * bondSwap j = 1 :=
  swapOp_mul_self _ _

theorem bondSwap_conjTranspose (j : Fin L) : (bondSwap j : Op d L)ᴴ = bondSwap j :=
  swapOp_conjTranspose _ _

theorem bondSwap_mul_cancel (j : Fin L) (X : Op d L) :
    bondSwap j * (bondSwap j * X) = X := by
  rw [← Matrix.mul_assoc, bondSwap_mul_self, Matrix.one_mul]

theorem mul_bondSwap_cancel (j : Fin L) (X : Op d L) :
    X * bondSwap j * bondSwap j = X := by
  rw [Matrix.mul_assoc, bondSwap_mul_self, Matrix.mul_one]

theorem ip_bondSwap_mul (j : Fin L) (X Y : Op d L) :
    ip (bondSwap j * X) Y = ip X (bondSwap j * Y) := by
  unfold ip
  rw [conjTranspose_mul, bondSwap_conjTranspose, Matrix.mul_assoc]

theorem ip_bondSwap_conj (j : Fin L) (X Y : Op d L) :
    ip (bondSwap j * X * bondSwap j) Y = ip X (bondSwap j * Y * bondSwap j) := by
  unfold ip
  rw [conjTranspose_mul, conjTranspose_mul, bondSwap_conjTranspose, Matrix.mul_assoc,
    ntrace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem bondSwap_mul_diff (j : Fin L) (X : Op d L) :
    bondSwap j * (X - bondSwap j * X * bondSwap j) = bondSwap j * X - X * bondSwap j := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, bondSwap_mul_self, Matrix.one_mul]

theorem diff_mul_bondSwap (j : Fin L) (X : Op d L) :
    (X - bondSwap j * X * bondSwap j) * bondSwap j = X * bondSwap j - bondSwap j * X := by
  rw [Matrix.sub_mul, mul_bondSwap_cancel]

/-- The families of operators indexed by the bonds of the ring, with the inner product
`⟨u, u'⟩ = Σ_j ⟨u_j, u'_j⟩`. -/
abbrev Fam (d L : ℕ) := PiLp 2 (fun _ : Fin L => Op d L)

/-- The gradient `(∇X)_j = (X - P_{j,j+1} X P_{j,j+1}) / √2` (proof of thm:noise-diffusion). -/
def grad : Op d L →ₗ[ℂ] Fam d L where
  toFun X := WithLp.toLp 2 fun j => ((1 / √2 : ℝ) : ℂ) • (X - bondSwap j * X * bondSwap j)
  map_add' X Y := by
    ext j : 1
    simp only [PiLp.add_apply, Matrix.mul_add, Matrix.add_mul, ← smul_add]
    congr 1; abel
  map_smul' c X := by
    ext j : 1
    simp only [PiLp.smul_apply, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    rw [smul_comm]

/-- The adjoint `∇* u = Σ_j (u_j - P_{j,j+1} u_j P_{j,j+1}) / √2` of the gradient. -/
def gradS : Fam d L →ₗ[ℂ] Op d L where
  toFun u := ∑ j, ((1 / √2 : ℝ) : ℂ) • (u j - bondSwap j * u j * bondSwap j)
  map_add' u u' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.add_apply, Matrix.mul_add, Matrix.add_mul, ← smul_add]
    congr 1; abel
  map_smul' c u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    rw [smul_comm]

/-- The twist `(T u)_j = i a P_{j,j+1} u_j` (proof of thm:noise-diffusion). -/
def tw (a : ℝ) : Fam d L →ₗ[ℂ] Fam d L where
  toFun u := WithLp.toLp 2 fun j => (Complex.I * a) • (bondSwap j * u j)
  map_add' u u' := by
    ext j : 1
    simp only [PiLp.add_apply, Matrix.mul_add, smul_add]
  map_smul' c u := by
    ext j : 1
    simp only [PiLp.smul_apply, RingHom.id_apply, Matrix.mul_smul]
    rw [smul_comm]

theorem grad_apply (X : Op d L) (j : Fin L) :
    grad X j = ((1 / √2 : ℝ) : ℂ) • (X - bondSwap j * X * bondSwap j) := rfl

theorem gradS_apply (u : Fam d L) :
    gradS u = ∑ j, ((1 / √2 : ℝ) : ℂ) • (u j - bondSwap j * u j * bondSwap j) := rfl

theorem tw_apply (a : ℝ) (u : Fam d L) (j : Fin L) :
    tw a u j = (Complex.I * a) • (bondSwap j * u j) := rfl

theorem grad_adjoint (X : Op d L) (u : Fam d L) : ⟪grad X, u⟫_ℂ = ⟪X, gradS u⟫_ℂ := by
  rw [PiLp.inner_apply, gradS_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [grad_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sub_left,
    inner_sub_right]
  simp only [inner_eq_ip, ip_bondSwap_conj]

theorem tw_skew (a : ℝ) (u u' : Fam d L) : ⟪tw a u, u'⟫_ℂ = -⟪u, tw a u'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tw_apply, tw_apply, inner_smul_left, inner_smul_right, inner_eq_ip, inner_eq_ip,
    ip_bondSwap_mul]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem tw_sq (a : ℝ) (u : Fam d L) : tw a (tw a u) = -((a : ℂ) ^ 2) • u := by
  ext j : 1
  rw [tw_apply, tw_apply, PiLp.smul_apply, Matrix.mul_smul, bondSwap_mul_cancel, smul_smul]
  congr 1
  linear_combination (a : ℂ) ^ 2 * Complex.I_sq

theorem ofReal_inv_sqrt_two_sq : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `∇*∇ = Σ_j (1 - U_j)` (proof of thm:noise-diffusion). -/
theorem gradS_grad (X : Op d L) :
    gradS (grad X) = ∑ j, (X - bondSwap j * X * bondSwap j) := by
  rw [gradS_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [grad_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc, bondSwap_mul_cancel, bondSwap_mul_self, Matrix.mul_one,
    ofReal_inv_sqrt_two_sq]
  module

/-- `∇* T ∇ X = i a Σ_j [P_{j,j+1}, X]` (proof of thm:noise-diffusion). -/
theorem gradS_tw_grad (a : ℝ) (X : Op d L) :
    gradS (tw a (grad X)) = (Complex.I * a) • ∑ j, (bondSwap j * X - X * bondSwap j) := by
  rw [gradS_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tw_apply, grad_apply]
  have h2 := ofReal_inv_sqrt_two_sq
  generalize ((1 / √2 : ℝ) : ℂ) = c at h2 ⊢
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc, bondSwap_mul_cancel, bondSwap_mul_self, Matrix.mul_one]
  match_scalars
  · linear_combination (2 * Complex.I * a) * h2
  · linear_combination (-2 * Complex.I * a) * h2

/-- eq:noise-grad: `𝓛 = -r ∇*(1 - T)∇` with `a = J/r`. -/
theorem generator_eq (J r : ℝ) (hr : r ≠ 0) (X : Op d L) :
    generator J r X = -(r : ℂ) • gradS (grad X - tw (J / r) (grad X)) := by
  rw [map_sub, gradS_tw_grad, gradS_grad, generator, smul_sub, smul_smul]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h1 : -(r : ℂ) * (Complex.I * ((J / r : ℝ) : ℂ)) = -(Complex.I * J) := by
    push_cast; field_simp
  rw [h1, neg_smul, neg_smul, sub_neg_eq_add, add_comm]
  congr 1
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  abel

/-- The generator as a linear map. -/
def generatorLin (J r : ℝ) : Op d L →ₗ[ℂ] Op d L where
  toFun := generator J r
  map_add' X Y := by
    unfold generator
    simp only [Matrix.mul_add, Matrix.add_mul]
    have h1 : ∀ j : Fin L, bondSwap j * X + bondSwap j * Y - (X * bondSwap j + Y * bondSwap j)
        = (bondSwap j * X - X * bondSwap j) + (bondSwap j * Y - Y * bondSwap j) := fun j => by
      abel
    have h2 : ∀ j : Fin L, bondSwap j * X * bondSwap j + bondSwap j * Y * bondSwap j - (X + Y)
        = (bondSwap j * X * bondSwap j - X) + (bondSwap j * Y * bondSwap j - Y) := fun j => by
      abel
    simp only [h1, h2, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' c X := by
    unfold generator
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← Finset.smul_sum, RingHom.id_apply,
      smul_add]
    rw [smul_comm, smul_comm (r : ℂ)]

theorem generatorLin_apply (J r : ℝ) (X : Op d L) : generatorLin J r X = generator J r X := rfl

/-- The real part of `⟨Y, (w - 𝓛) Y⟩` is `w ‖Y‖² + r ‖∇Y‖²`. -/
theorem re_inner_resolvent (J r : ℝ) (hr : r ≠ 0) (w : ℝ) (Y : Op d L) :
    (⟪Y, (w : ℂ) • Y - generator J r Y⟫_ℂ).re = w * ‖Y‖ ^ 2 + r * ‖grad Y‖ ^ 2 := by
  rw [generator_eq J r hr, inner_sub_right, inner_smul_right, inner_smul_right, ← grad_adjoint,
    inner_sub_right, inner_self_ofReal, inner_self_ofReal]
  have h := re_inner_skew (tw_skew (J / r)) (grad Y)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.neg_re, Complex.neg_im, neg_zero, h]
  ring

/-- For `w > 0` and `r > 0` the operator `w - 𝓛` is injective. -/
theorem resolvent_injective (J r : ℝ) (hr : 0 < r) (w : ℝ) (hw : 0 < w) :
    Function.Injective (fun Y : Op d L => (w : ℂ) • Y - generator J r Y) := by
  have key : ∀ Y : Op d L, (w : ℂ) • Y - generator J r Y = 0 → Y = 0 := by
    intro Y hY
    have h := re_inner_resolvent J r hr.ne' w Y
    rw [hY, inner_zero_right, Complex.zero_re] at h
    have h1 : 0 ≤ r * ‖grad Y‖ ^ 2 := by positivity
    have h2 : ‖Y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Y‖]
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  intro Y Y' h
  have h' : (w : ℂ) • (Y - Y') - generator J r (Y - Y') = 0 := by
    have := (generatorLin J r).map_sub Y Y'
    simp only [generatorLin_apply] at this
    rw [this, smul_sub]
    simp only [] at h
    rw [sub_sub_sub_comm, h, sub_self]
  exact sub_eq_zero.1 (key _ h')

/-- For `w > 0` and `r > 0` the operator `w - 𝓛` is invertible (thm:noise-diffusion). -/
theorem resolvent_bijective (J r : ℝ) (hr : 0 < r) (w : ℝ) (hw : 0 < w) :
    Function.Bijective (fun Y : Op d L => (w : ℂ) • Y - generator J r Y) := by
  have hinj := resolvent_injective (d := d) (L := L) J r hr w hw
  refine ⟨hinj, ?_⟩
  let A : Op d L →ₗ[ℂ] Op d L := (w : ℂ) • LinearMap.id - generatorLin J r
  have hA : (fun Y : Op d L => (w : ℂ) • Y - generator J r Y) = A := by
    funext Y; rfl
  rw [hA] at hinj ⊢
  exact LinearMap.surjective_of_injective hinj

end Kpz.Noise
