import Kpz.ThermalTransport.ProductNorm
import Kpz.ThermalTransport.Train

/-!
# A volume-independent cost for a stack of small boundary perturbations

In imaginary time the derivative of the sweep is the difference of
two products. Each product contains a single evolved end interaction.
Gronwall's inequality gives an exponential bound whose logarithm is
linear in the size of the end interactions. It therefore allows a
number of sweeps proportional to the auxiliary spin.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Auxiliary

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (H U X Y : Matrix ι ι ℂ) (θ : ℝ)

theorem imaginary_mul (A B : Matrix ι ι ℂ) :
    imaginary H θ (A * B) = imaginary H θ A * imaginary H θ B := by
  simp only [imaginary,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (weight H θ),weight_mul_neg,Matrix.one_mul]

theorem imaginary_slide (hs : SemiconjBy U (H+X) (H+Y)) :
    imaginary H θ (H*U-U*H) =
      imaginary H θ U * imaginary H θ X - imaginary H θ Y * imaginary H θ U := by
  have he := hs.eq
  rw [Matrix.mul_add,Matrix.add_mul] at he
  have h' : H*U-U*H = U*X-Y*U := by rw [sub_eq_sub_iff_add_eq_add,← he,add_comm]
  rw [h',← imaginary_mul,← imaginary_mul,imaginary,imaginary,imaginary,Matrix.mul_sub,Matrix.sub_mul]

theorem imaginary_diff (hU : ‖U‖ = 1) (hs : SemiconjBy U (H+X) (H+Y)) {B : ℝ}
    (hb : 0 ≤ B)
    (hX : ∀ t : ℝ, |t| ≤ |θ| → ‖imaginary H t X‖ ≤ B)
    (hY : ∀ t : ℝ, |t| ≤ |θ| → ‖imaginary H t Y‖ ≤ B) :
    ‖imaginary H θ U - U‖ ≤ Real.exp (2 * |θ| * B) - 1 := by
  let K := 2 * |θ| * B
  let f (t : ℝ) := imaginary H (t*θ) U - U
  let g (t : ℝ) := θ • imaginary H (t*θ) (H*U-U*H)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have h : HasDerivAt (fun t : ℝ => t*θ) θ t := by
      simpa using (hasDerivAt_id' t).mul_const θ
    exact ((hasDerivAt_imaginary H U (t*θ)).scomp t h).sub_const U
  have hk (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖g t‖ ≤ K * ‖f t‖ + K := by
    have hθ : |t*θ| ≤ |θ| := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le
    have hu : ‖imaginary H (t*θ) U‖ ≤ ‖f t‖ + 1 :=
      (norm_le_norm_sub_add (imaginary H (t*θ) U) U).trans_eq (by rw [hU])
    unfold g
    rw [norm_smul,Real.norm_eq_abs,imaginary_slide _ _ _ _ _ hs]
    calc
      _ ≤ |θ| * ((‖f t‖+1) * B + B * (‖f t‖+1)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
          ((norm_mul_le _ _).trans ?_))
        · exact mul_le_mul hu (hX _ hθ) (norm_nonneg _) (by positivity)
        · exact mul_le_mul (hY _ hθ) hu (norm_nonneg _) hb
      _ = _ := by unfold K; ring
  have h₀ : ‖f 0‖ ≤ 0 := by simp [f]
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) h₀ hk 1 ⟨zero_le_one,le_rfl⟩
  have he : gronwallBound 0 K K 1 = Real.exp K - 1 := by
    by_cases hz : K = 0
    · simp [hz,gronwallBound_K0]
    · simp [gronwallBound_of_K_ne_0 hz,div_self hz]
  rw [sub_zero,he] at h
  simpa only [f,one_mul] using h

end General

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d n : ℕ} [NeZero d] (η : Bond d) (θ : ℝ)

/-- The coefficient of the size of the boundary terms in the exponent. -/
def trainRate := 4 * |θ| * localityFactor η θ

theorem trainRate_nonneg : 0 ≤ trainRate η θ :=
  mul_nonneg (by positivity) (localityFactor_pos _ _).le

theorem Perturbation.imaginary_bound {i : Fin (n+1)} {X : Joint α d (n+1)} {B : ℝ}
    (h : Perturbation i X B) (t : ℝ) (ht : |t| ≤ |θ|) :
    ‖imaginary (free η α n) t X‖ ≤ 2 * (B * localityFactor η θ) := by
  refine (joint_imaginary_bound η t X h.site).trans ?_
  have h₀ := h.nonneg
  have h₁ := h.bound
  unfold localityFactor
  gcongr

theorem slide_diff {i j : Fin (n+1)} {U X Y : Joint α d (n+1)} {B : ℝ}
    (hU : ‖U‖ = 1) (hs : SemiconjBy U (free η α n+X) (free η α n+Y))
    (hX : Perturbation i X B) (hY : Perturbation j Y B) :
    ‖imaginary (free η α n) θ U - U‖ ≤ Real.exp (trainRate η θ * B) - 1 := by
  have h₀ := hX.nonneg
  have h₁ := localityFactor_pos η θ
  refine (imaginary_diff _ _ _ _ θ hU hs (by positivity) (hX.imaginary_bound η θ)
    (hY.imaginary_bound η θ)).trans_eq ?_
  unfold trainRate
  ring_nf
variable {η}

theorem norm_unitary {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) : ‖U‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hu,norm_one] at h
  nlinarith [norm_nonneg U]

theorem slide_cost {i j : Fin (n+1)} {U X Y : Joint α d (n+1)} {B : ℝ}
    (hu : Uᴴ * U = 1) (hs : SemiconjBy U (free η α n+X) (free η α n+Y))
    (hX : Perturbation i X B) (hY : Perturbation j Y B) (A : Joint α d (n+1)) :
    thermal η θ (Uᴴ * A * U) ≤ Real.exp (trainRate η (θ/2) * B) * thermal η θ A := by
  have hU := norm_unitary hu
  have h₁ := slide_diff η (θ/2) hU hs hX hY
  have h₂ := norm_le_norm_sub_add (imaginary (free η α n) (θ/2) U) U
  have h₃ := thermal_left η θ Uᴴ A
  rw [Matrix.l2_opNorm_conjTranspose,hU,one_mul] at h₃
  exact (thermal_right _ _ _ _).trans (mul_le_mul (by linarith) h₃
    (thermal_nonneg _ _ _) (Real.exp_pos _).le)

theorem slide_incoming {i j : Fin (n+1)} {U X Y : Joint α d (n+1)} {B : ℝ}
    (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1) (hs : SemiconjBy U (free η α n+X) (free η α n+Y))
    (hX : Perturbation i X B) (hY : Perturbation j Y B) (A : Joint α d (n+1)) :
    ‖gibbs (free η α n) θ (Uᴴ * A * U) - gibbs (free η α n) θ A‖ ≤
      (Real.exp (trainRate η θ * B) - 1) * ‖A‖ := by
  let H := free η α n
  have he : gibbs H θ (Uᴴ * A * U) = gibbs H θ (imaginary H θ U * Uᴴ * A) := by
    rw [gibbs,gibbs,imaginary,← Matrix.mul_assoc _ _ U,Matrix.trace_mul_comm _ U]
    simp only [← Matrix.mul_assoc,weight_mul_neg,Matrix.one_mul]
  have hU := norm_unitary hu
  rw [he,← gibbs_sub,show imaginary H θ U * Uᴴ * A - A = (imaginary H θ U-U) * Uᴴ * A by
    rw [Matrix.sub_mul,hu',Matrix.sub_mul,Matrix.one_mul]]
  refine (norm_gibbs_le _ _ _ (free_herm η)).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)))
  rw [Matrix.l2_opNorm_conjTranspose,hU,mul_one]
  exact slide_diff η θ hU hs hX hY

end Kpz.ThermalTransport.Auxiliary

namespace Kpz.ThermalTransport.Train
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d n : ℕ} [NeZero d] {η : Bond d} {R : Gate α d} (T : Train η R)
    (β : ℝ) (M : Joint α d (n+1))

theorem cost : thermal η β (R.Ugᴴ * M * R.Ug) ≤
    Real.exp (trainRate η (β/2) * T.B) * thermal η β M :=
  slide_cost β R.Ug_unitary.1 (T.slide n) (T.local_term n false) (T.local_term n true) M

theorem reverseCost : thermal η β (R.Ug * M * R.Ugᴴ) ≤
    Real.exp (trainRate η (β/2) * T.B) * thermal η β M := by
  have hs := congrArg Matrix.conjTranspose (T.slide n).eq
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(T.local_term _ _).hermitian,
    (T.local_term _ _).hermitian] at hs
  have hu : (R.Ug (r := n+1))ᴴᴴ * R.Ugᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose,R.Ug_unitary.2]
  simpa only [Matrix.conjTranspose_conjTranspose] using slide_cost β hu
    (show SemiconjBy _ _ _ from hs.symm) (T.local_term n true) (T.local_term n false) M

theorem incoming :
    ‖gibbs (free η α n) β (R.Ugᴴ * M * R.Ug) - gibbs (free η α n) β M‖ ≤
      (Real.exp (trainRate η β * T.B) - 1) * ‖M‖ :=
  slide_incoming β R.Ug_unitary.1 R.Ug_unitary.2 (T.slide n)
    (T.local_term n false) (T.local_term n true) M

end Kpz.ThermalTransport.Train
