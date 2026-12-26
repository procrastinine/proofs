import Kpz.ThermalRegister.CutMetric
import Kpz.LaxFamily.PairTrick
import Kpz.Profile.ScatterBlockNorm

/-!
# Continuity of Gibbs states in the operator norm

Two energies of a finite system whose difference is small in operator norm
have close Gibbs expectations for all observables. The bound does
not depend on the size of the system or on the locality of the difference. For the
proof one compares the square roots of the two weights in the
eigenbases of the two energies.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCorrected

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Matrix ι ι ℂ} {β : ℝ}

theorem exp_difference (a b : ℝ) : (Real.exp (-(a/2))-Real.exp (-(b/2)))^2 ≤ (a-b)^2/4*(Real.exp (-a)+Real.exp (-b)) := by
  have h (u v : ℝ) (huv : v ≤ u) : (Real.exp u-Real.exp v)^2 ≤ (u-v)^2*(Real.exp (2*u)+Real.exp (2*v)) := by
    have h₁ : Real.exp u-Real.exp v ≤ Real.exp u*(u-v) := by
      have h₂ : Real.exp v = Real.exp u*Real.exp (v-u) := by rw [← Real.exp_add]; congr 1; ring
      have h₃ := Real.add_one_le_exp (v-u)
      have h₄ := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos u).le
      rw [h₂]
      linarith
    have h₂ : 0 ≤ Real.exp u-Real.exp v := sub_nonneg.mpr (Real.exp_le_exp.mpr huv)
    have h₃ : Real.exp (2*u) = Real.exp u^2 := by rw [sq,← Real.exp_add]; congr 1; ring
    have h₄ := pow_le_pow_left₀ h₂ h₁ 2
    have h₅ := mul_nonneg (sq_nonneg (u-v)) (Real.exp_pos (2*v)).le
    rw [h₃]
    nlinarith
  have e₁ : -a = 2*(-(a/2)) := by ring
  have e₂ : -b = 2*(-(b/2)) := by ring
  rcases le_total b a with hab|hab
  · have h₁ := h (-(b/2)) (-(a/2)) (by linarith)
    rw [e₁,e₂]
    nlinarith
  · have h₁ := h (-(a/2)) (-(b/2)) (by linarith)
    rw [e₁,e₂]
    nlinarith

/-- An eigenbasis of a hermitian matrix. -/
theorem exists_eigenbasis (hH : Hᴴ = H) : ∃ (U : Matrix ι ι ℂ) (E : ι → ℝ), Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧
    H = U*diagonal (fun i => (E i : ℂ))*Uᴴ ∧ ∀ t : ℝ, weight H t = U*diagonal (fun i => (Real.exp (-(t*E i)) : ℂ))*Uᴴ := by
  have h : H.IsHermitian := hH
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  have h₁ : Uᴴ*U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have h₂ : U*Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have h₃ : H = U*diagonal (fun i => (h.eigenvalues i : ℂ))*Uᴴ := h.spectral_theorem
  refine ⟨U,h.eigenvalues,h₁,h₂,h₃,fun t => ?_⟩
  have hu : IsUnit U := ⟨⟨U,Uᴴ,h₂,h₁⟩,rfl⟩
  have hi : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv h₁
  have h₄ : t•(-H) = U*diagonal (fun i => ((-(t*h.eigenvalues i) : ℝ) : ℂ))*U⁻¹ := by
    have h₅ : diagonal (fun i => ((-(t*h.eigenvalues i) : ℝ) : ℂ)) = t•(-diagonal (fun i => (h.eigenvalues i : ℂ))) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [hi,h₅,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_neg,Matrix.neg_mul,← h₃]
  rw [weight,h₄,Matrix.exp_conj _ _ hu,Matrix.exp_diagonal,hi,Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp]

theorem norm_isometry {U : Matrix ι ι ℂ} (h : Uᴴ*U = 1) : ‖U‖ ≤ 1 := by
  have h₁ := l2_opNorm_conjTranspose_mul_self U
  rw [h] at h₁
  rcases isEmpty_or_nonempty ι with hι|hι
  · rw [Subsingleton.elim U 0,norm_zero]
    exact zero_le_one
  · rw [norm_one] at h₁
    nlinarith [norm_nonneg U]

theorem partition_basis {U : Matrix ι ι ℂ} {E : ι → ℝ} {t : ℝ} (h : Uᴴ*U = 1)
    (hw : weight H t = U*diagonal (fun i => (Real.exp (-(t*E i)) : ℂ))*Uᴴ) :
    (ThermalState.partition H t).re = ∑ i, Real.exp (-(t*E i)) := by
  rw [ThermalState.partition,hw,Matrix.trace_mul_comm,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.trace_diagonal,Complex.re_sum]
  exact sum_congr rfl fun i _ => Complex.ofReal_re _

theorem row_norm [Nonempty ι] (X : Matrix ι ι ℂ) (i : ι) : ∑ j, ‖X i j‖^2 ≤ ‖X‖^2 := by
  have h₁ : (X*Xᴴ) i i = ((∑ j, ‖X i j‖^2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply,Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h₂ : ‖(X*Xᴴ) i i‖ ≤ ‖X*Xᴴ‖ := Kpz.Profile.Scatter.norm_coefficient _ i i
  have h₃ : ‖X*Xᴴ‖ ≤ ‖X‖^2 := by
    refine (norm_mul_le _ _).trans_eq ?_
    rw [l2_opNorm_conjTranspose,sq]
  rw [h₁,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at h₂
  exact h₂.trans h₃

/-- The square roots of the weights are close in the Hilbert–Schmidt norm. -/
theorem weight_stability [Nonempty ι] (hH : Hᴴ = H) (hK : Kᴴ = K) (β : ℝ) :
    hr (weight H (β/2)-weight K (β/2))^2 ≤ (|β| * ‖H-K‖)^2/4*((ThermalState.partition H β).re+(ThermalState.partition K β).re) := by
  obtain ⟨U,E,hU,hU',e₁,e₂⟩ := exists_eigenbasis hH
  obtain ⟨V,F,hV,hV',f₁,f₂⟩ := exists_eigenbasis hK
  let M := Uᴴ*V
  have hM (a b : ι → ℂ) : Uᴴ*(U*diagonal a*Uᴴ-V*diagonal b*Vᴴ)*V = Matrix.of fun i j => (a i-b j)*M i j := by
    have k₁ : Uᴴ*(U*diagonal a*Uᴴ-V*diagonal b*Vᴴ)*V = diagonal a*M-M*diagonal b := by
      rw [Matrix.mul_sub,Matrix.sub_mul]
      congr 1
      · calc Uᴴ*(U*diagonal a*Uᴴ)*V = Uᴴ*U*diagonal a*(Uᴴ*V) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU,Matrix.one_mul]
      · calc Uᴴ*(V*diagonal b*Vᴴ)*V = Uᴴ*V*diagonal b*(Vᴴ*V) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hV,Matrix.mul_one]
    rw [k₁]
    ext i j
    rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.of_apply]
    ring
  have hn (X : Matrix ι ι ℂ) : hr (Uᴴ*X*V) = hr X := by
    rw [hr_mul_unitary_right hV',hr_mul_isometry (by rw [conjTranspose_conjTranspose]; exact hU')]
  let D := Uᴴ*(H-K)*V
  have hD : ‖D‖ ≤ ‖H-K‖ := by
    have k₁ : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_isometry hU
    calc ‖D‖ ≤ ‖Uᴴ‖*‖H-K‖*‖V‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1*‖H-K‖*1 := by
          have := norm_isometry hV
          gcongr
      _ = _ := by ring
  have hDe (i j : ι) : D i j = ((E i:ℂ)-(F j:ℂ))*M i j := by
    have k₁ : D = Matrix.of fun i j => ((E i:ℂ)-(F j:ℂ))*M i j := by
      rw [← hM,← e₁,← f₁]
    rw [k₁]
    rfl
  have hZ : (ThermalState.partition H β).re = ∑ i, Real.exp (-(β*E i)) := partition_basis hU (e₂ β)
  have hZ' : (ThermalState.partition K β).re = ∑ i, Real.exp (-(β*F i)) := partition_basis hV (f₂ β)
  have h₁ : hr (weight H (β/2)-weight K (β/2))^2 = ∑ i, ∑ j, (Real.exp (-(β/2*E i))-Real.exp (-(β/2*F j)))^2*‖M i j‖^2 := by
    rw [← hn,e₂,f₂,hM,hr_sq_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply,norm_mul,mul_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h₂ (i j : ι) : (Real.exp (-(β/2*E i))-Real.exp (-(β/2*F j)))^2*‖M i j‖^2 ≤
      β^2/4*(Real.exp (-(β*E i))*‖D i j‖^2+Real.exp (-(β*F j))*‖D i j‖^2) := by
    have k₁ := exp_difference (β*E i) (β*F j)
    have k₂ : ‖D i j‖^2 = (E i-F j)^2*‖M i j‖^2 := by
      rw [hDe,norm_mul,mul_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [show β/2*E i = β*E i/2 by ring,show β/2*F j = β*F j/2 by ring,k₂]
    refine (mul_le_mul_of_nonneg_right k₁ (sq_nonneg _)).trans_eq ?_
    ring
  have h₃ (i : ι) : ∑ j, ‖D i j‖^2 ≤ ‖H-K‖^2 := (row_norm D i).trans (pow_le_pow_left₀ (norm_nonneg _) hD 2)
  have h₄ (j : ι) : ∑ i, ‖D i j‖^2 ≤ ‖H-K‖^2 := by
    have k₁ := row_norm Dᴴ j
    rw [l2_opNorm_conjTranspose] at k₁
    simp only [conjTranspose_apply,norm_star] at k₁
    exact k₁.trans (pow_le_pow_left₀ (norm_nonneg _) hD 2)
  rw [h₁,hZ,hZ']
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h₂ i j).trans ?_
  have h₅ : ∑ i, ∑ j, β^2/4*(Real.exp (-(β*E i))*‖D i j‖^2+Real.exp (-(β*F j))*‖D i j‖^2) =
      β^2/4*(∑ i, Real.exp (-(β*E i))*∑ j, ‖D i j‖^2+∑ j, Real.exp (-(β*F j))*∑ i, ‖D i j‖^2) := by
    simp only [← mul_sum,sum_add_distrib]
    congr 2
    rw [sum_comm]
    simp only [mul_sum]
  rw [h₅]
  have h₆ : ∑ i, Real.exp (-(β*E i))*∑ j, ‖D i j‖^2 ≤ (∑ i, Real.exp (-(β*E i)))*‖H-K‖^2 := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₃ i) (Real.exp_pos _).le
  have h₇ : ∑ j, Real.exp (-(β*F j))*∑ i, ‖D i j‖^2 ≤ (∑ j, Real.exp (-(β*F j)))*‖H-K‖^2 := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₄ i) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (add_le_add h₆ h₇) (by positivity)).trans_eq ?_
  rw [mul_pow,sq_abs]
  ring

theorem trace_pair (X Y : Matrix ι ι ℂ) : ‖trace (Xᴴ*Y)‖ ≤ hr X*hr Y := by
  rw [← inner_rsEquiv]
  exact norm_inner_le_norm _ _

theorem hr_operator (A X : Matrix ι ι ℂ) : hr (A*X) ≤ ‖A‖*hr X := hr_mul_le (D:=A) (norm_nonneg _) (fun v =>
  Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv ι ℂ).symm v)) X

/-- The unnormalized expectations of two energies. -/
theorem trace_stability [Nonempty ι] (hH : Hᴴ = H) (hK : Kᴴ = K) (β : ℝ) (A : Matrix ι ι ℂ) :
    ‖trace (weight K β*A)-trace (weight H β*A)‖ ≤
      |β| * ‖H-K‖*((ThermalState.partition H β).re+(ThermalState.partition K β).re)*‖A‖ := by
  let h := weight H (β/2)
  let k := weight K (β/2)
  have hh : hᴴ = h := weight_conjTranspose H _ hH
  have hk : kᴴ = k := weight_conjTranspose K _ hK
  have h₁ : weight H β = h*h := by rw [← weight_add,add_halves]
  have h₂ : weight K β = k*k := by rw [← weight_add,add_halves]
  have hz₁ : hr h^2 = (ThermalState.partition H β).re := by rw [hr_sq,hh,← h₁]; rfl
  have hz₂ : hr k^2 = (ThermalState.partition K β).re := by rw [hr_sq,hk,← h₂]; rfl
  have h₃ : trace (weight K β*A)-trace (weight H β*A) = -(trace (kᴴ*((h-k)*A))+trace ((h-k)ᴴ*(h*A))) := by
    rw [h₁,h₂,hk,conjTranspose_sub,hh,hk,← trace_add,← trace_sub,← trace_neg]
    congr 1
    noncomm_ring
  have ha (X : Matrix ι ι ℂ) : hr (X*A) ≤ ‖A‖*hr X := by
    rw [← hr_conjTranspose,conjTranspose_mul,← hr_conjTranspose X,← l2_opNorm_conjTranspose A]
    exact hr_operator _ _
  have hs := weight_stability hH hK β
  rw [← hz₁,← hz₂] at hs ⊢
  let u := |β| * ‖H-K‖
  have hu : 0 ≤ u := by positivity
  have hd : hr (h-k) ≤ u/2*(hr h+hr k) := by
    refine le_of_sq_le_sq (hs.trans ?_) (by have := hr_nonneg h; have := hr_nonneg k; positivity)
    have := mul_nonneg (sq_nonneg u) (mul_nonneg (hr_nonneg h) (hr_nonneg k))
    change u^2/4*_ ≤ _
    nlinarith
  rw [h₃,norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add (trace_pair _ _) (trace_pair _ _)).trans ?_)
  have k₁ := hr_nonneg h
  have k₂ := hr_nonneg k
  have k₃ := hr_nonneg (h-k)
  have k₄ := norm_nonneg A
  calc hr k*hr ((h-k)*A)+hr (h-k)*hr (h*A) ≤ hr k*(‖A‖*hr (h-k))+hr (h-k)*(‖A‖*hr h) := by
        have := ha (h-k)
        have := ha h
        gcongr
    _ = hr (h-k)*((hr h+hr k)*‖A‖) := by ring
    _ ≤ u/2*(hr h+hr k)*((hr h+hr k)*‖A‖) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ u*(hr h^2+hr k^2)*‖A‖ := by
        have k₅ : (hr h+hr k)^2 ≤ 2*(hr h^2+hr k^2) := by nlinarith [sq_nonneg (hr h-hr k)]
        have k₆ := mul_le_mul_of_nonneg_left k₅ (mul_nonneg hu k₄)
        linarith

/-- Gibbs expectations depend continuously on the energy in the operator norm. -/
theorem gibbs_stability [Nonempty ι] (hH : Hᴴ = H) (hK : Kᴴ = K) (β : ℝ) (A : Matrix ι ι ℂ) :
    ‖gibbs K β A-gibbs H β A‖ ≤ 8*(|β| * ‖H-K‖)*‖A‖ := by
  let u := |β| * ‖H-K‖
  have hu : 0 ≤ u := by positivity
  have ha := norm_nonneg A
  have g₁ := norm_gibbs_le H A β hH
  have g₂ := norm_gibbs_le K A β hK
  change _ ≤ 8*u*‖A‖
  by_cases h : 1/4 ≤ u
  · refine (norm_sub_le _ _).trans ?_
    nlinarith
  push Not at h
  have p₁ := partition_pos H β hH
  have p₂ := partition_pos K β hK
  let Z := (ThermalState.partition H β).re
  let Z' := (ThermalState.partition K β).re
  have hZ : ThermalState.partition H β = (Z:ℂ) := by apply Complex.ext <;> simp [Z,partition_im H β hH]
  have hZ' : ThermalState.partition K β = (Z':ℂ) := by apply Complex.ext <;> simp [Z',partition_im K β hK]
  have hz : |Z'-Z| ≤ u*(Z+Z') := by
    have h₁ := trace_stability hH hK β (1 : Matrix ι ι ℂ)
    rw [Matrix.mul_one,Matrix.mul_one,norm_one,mul_one] at h₁
    change ‖ThermalState.partition K β-ThermalState.partition H β‖ ≤ _ at h₁
    rw [hZ,hZ',← Complex.ofReal_sub,Complex.norm_real] at h₁
    exact h₁
  have hz₁ : Z' ≤ 2*Z := by
    have := (le_abs_self _).trans hz
    nlinarith
  have h₁ := trace_stability hH hK β A
  have e₁ : trace (weight H β*A) = (Z:ℂ)*gibbs H β A := by
    rw [gibbs,hZ,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p₁.ne')]
  have e₂ : trace (weight K β*A) = (Z':ℂ)*gibbs K β A := by
    rw [gibbs,hZ',mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p₂.ne')]
  rw [e₁,e₂] at h₁
  have h₂ : (Z:ℂ)*(gibbs K β A-gibbs H β A) = ((Z':ℂ)*gibbs K β A-(Z:ℂ)*gibbs H β A)-((Z'-Z:ℝ):ℂ)*gibbs K β A := by
    push_cast
    ring
  have h₃ : Z*‖gibbs K β A-gibbs H β A‖ ≤ Z*(8*u*‖A‖) := by
    have k₁ := congrArg norm h₂
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p₁] at k₁
    rw [k₁]
    refine (norm_sub_le _ _).trans ((add_le_add h₁ (?_ : _ ≤ u*(Z+Z')*‖A‖)).trans ?_)
    · rw [norm_mul,Complex.norm_real]
      exact mul_le_mul hz g₂ (norm_nonneg _) (by positivity)
    · change u*(Z+Z')*‖A‖+u*(Z+Z')*‖A‖ ≤ _
      have := mul_le_mul_of_nonneg_left hz₁ (mul_nonneg hu ha)
      nlinarith [mul_nonneg (mul_nonneg hu ha) p₁.le]
  exact le_of_mul_le_mul_left h₃ p₁

end Kpz.ThermalCorrected
