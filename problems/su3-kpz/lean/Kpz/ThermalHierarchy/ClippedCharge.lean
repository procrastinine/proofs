import Kpz.ThermalHierarchy.Fourth
import Kpz.ThermalHierarchy.RingDynamics
import Kpz.ThermalHierarchy.ScaleSplit

/-!
# A bounded function of a conserved charge

A conserved charge is replaced by its value cut off at a level `Λ`. The
bounded operator commutes with the dynamics. By the bounds on the partition
function at small tilts, the part cut off has a Gaussian tail in the Gibbs
state. Multiplication by the cut-off charge on the right of an observable is
an operator of norm at most `Λ` on the Gibbs Hilbert space.
-/

noncomputable section

open Matrix Set Kpz.Singlet Kpz.Lax Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder InnerProductSpace ComplexOrder

namespace Kpz.ThermalHierarchy.Clip

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ} {β Λ : ℝ}

/-- The cut-off of a real number at the level `Λ`. -/
def cut (Λ x : ℝ) : ℝ := max (-Λ) (min Λ x)

lemma cut_continuous (Λ : ℝ) : Continuous (cut Λ) := by unfold cut; fun_prop

lemma cut_abs (hΛ : 0 ≤ Λ) (x : ℝ) : |cut Λ x| ≤ Λ :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

/-- The part that is cut off is small compared with the exponential of the charge. -/
lemma tail_bound (hΛ : 0 ≤ Λ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (x - cut Λ x)^2 ≤ 2/r^2*Real.exp (-(r*Λ))*(Real.exp (2*r*x) + Real.exp (2*r*(-x))) := by
  have hrhs : 0 ≤ 2/r^2*Real.exp (-(r*Λ))*(Real.exp (2*r*x) + Real.exp (2*r*(-x))) := by positivity
  by_cases h : |x| ≤ Λ
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [cut,min_eq_right h₂,max_eq_right h₁,sub_self]
    simpa using hrhs
  push Not at h
  have h₁ : (x - cut Λ x)^2 ≤ x^2 := by
    unfold cut
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h
      rw [min_eq_left h.le,max_eq_right (by linarith)]
      nlinarith
    · rw [abs_of_nonpos hx] at h
      rw [min_eq_right (by linarith),max_eq_left (by linarith)]
      nlinarith
  have h₂ : (r*|x|)^2/2 ≤ Real.exp (r*|x|) := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ r*|x|)
    nlinarith [mul_nonneg hr.le (abs_nonneg x)]
  have h₃ : Real.exp (2*r*|x|) ≤ Real.exp (2*r*x) + Real.exp (2*r*(-x)) := by
    rcases abs_choice x with hx | hx <;> rw [hx]
    · linarith [Real.exp_pos (2*r*(-x))]
    · linarith [Real.exp_pos (2*r*x)]
  have h₄ : 1 ≤ Real.exp (-(r*Λ))*Real.exp (r*|x|) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  have h₅ : x^2 = 2/r^2*((r*|x|)^2/2) := by
    rw [mul_pow,sq_abs]; field_simp
  calc _ ≤ x^2 := h₁
    _ = 2/r^2*((r*|x|)^2/2) := h₅
    _ ≤ 2/r^2*(Real.exp (r*|x|)*(Real.exp (-(r*Λ))*Real.exp (r*|x|))) := by
      refine mul_le_mul_of_nonneg_left (h₂.trans ?_) (by positivity)
      exact le_mul_of_one_le_right (Real.exp_pos _).le h₄
    _ = 2/r^2*Real.exp (-(r*Λ))*Real.exp (2*r*|x|) := by
      rw [show 2*r*|x| = r*|x| + r*|x| by ring,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)

/-- The charge cut off at the level `Λ`. -/
def clip (Λ : ℝ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc (cut Λ) X

lemma clip_herm : (clip Λ X)ᴴ = clip Λ X := (cfc_predicate (cut Λ) X : IsSelfAdjoint _)

lemma clip_commute (hc : Commute H X) : Commute H (clip Λ X) :=
  (Commute.cfc_real hc.symm (cut Λ)).symm

lemma exp_cfc (hx : Xᴴ = X) (a : ℝ) : NormedSpace.exp (a • X) = cfc (fun x => Real.exp (a*x)) X := by
  have hsa : IsSelfAdjoint X := hx
  have h₁ : IsSelfAdjoint (a • X) := IsSelfAdjoint.smul (IsSelfAdjoint.all a) hsa
  rw [← CFC.real_exp_eq_normedSpace_exp h₁,← cfc_comp_smul a Real.exp X]
  rfl

/-- The Gibbs second moment of the part that is cut off. -/
theorem clip_tail (hH : Hᴴ = H) (hx : Xᴴ = X) (hΛ : 0 ≤ Λ) {r : ℝ} (hr : 0 < r) :
    (gibbs H β ((X - clip Λ X)^2)).re ≤ 2/r^2*Real.exp (-(r*Λ))*
      ((gibbs H β (NormedSpace.exp ((2*r) • X))).re +
        (gibbs H β (NormedSpace.exp ((2*r) • (-X)))).re) := by
  have hsa : IsSelfAdjoint X := hx
  have h₁ : (X - clip Λ X)^2 = cfc (fun x => (x - cut Λ x)^2) X := by
    have hcont := (cut_continuous Λ).continuousOn (s := spectrum ℝ X)
    rw [cfc_pow (fun x => x - cut Λ x) 2 X (continuousOn_id.sub hcont),
      cfc_sub (fun x => x) (cut Λ) X continuousOn_id hcont]
    rw [cfc_id' ℝ X]
    rfl
  have h₂ : cfc (fun x => (x - cut Λ x)^2) X ≤ (2/r^2*Real.exp (-(r*Λ))) •
      (NormedSpace.exp ((2*r) • X) + NormedSpace.exp ((2*r) • (-X))) := by
    have h₃ : NormedSpace.exp ((2*r) • (-X)) = cfc (fun x => Real.exp (2*r*(-x))) X := by
      rw [smul_neg,← neg_smul,exp_cfc hx]
      congr 1; funext x; congr 1; ring
    rw [exp_cfc hx,h₃,← cfc_add X _ _ (by fun_prop) (by fun_prop),
      ← cfc_smul _ _ X (by fun_prop)]
    refine cfc_mono (fun x _ => tail_bound hΛ hr x) ?_ (by fun_prop)
    exact ((continuous_id.sub (cut_continuous Λ)).pow 2).continuousOn
  rw [h₁]
  have h₃ := gibbs_nonnegative hH β (sub_nonneg.mpr h₂)
  rw [gibbs_sub,gibbs_real_smul,gibbs_add] at h₃
  have h₄ := (Complex.nonneg_iff.mp h₃).1
  rw [Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re] at h₄
  linarith

lemma clip_norm (hΛ : 0 ≤ Λ) : ‖clip Λ X‖ ≤ Λ := norm_cfc_le hΛ fun x _ => cut_abs hΛ x

/-- Multiplication on the right, as an operator on the Hilbert--Schmidt space. -/
def rightMul (Y : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => hsEquiv (hsEquiv.symm v * Y)
    map_add' := by intros; rw [map_add,add_mul,map_add]
    map_smul' := by intros; rw [map_smul,Matrix.smul_mul,map_smul]; rfl }

lemma rightMul_hs (Y Z : Matrix ι ι ℂ) : rightMul Y (hsEquiv Z) = hsEquiv (Z*Y) := by
  change hsEquiv (hsEquiv.symm (hsEquiv Z) * Y) = _
  rw [LinearEquiv.symm_apply_apply]

lemma rightMul_norm (Y : Matrix ι ι ℂ) : ‖rightMul Y‖ ≤ ‖Y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  obtain ⟨Z,rfl⟩ := hsEquiv.surjective v
  rw [rightMul_hs]
  have h := Weighted.right (0 : Matrix ι ι ℂ) 0 Z Y
  have h₁ (A : Matrix ι ι ℂ) : Weighted.rep (0 : Matrix ι ι ℂ) 0 A = hsEquiv A := by
    change hsEquiv (A * weight 0 (0/2)) = _
    rw [zero_div,weight_zero,mul_one]
  rw [h₁,h₁] at h
  refine h.trans (le_of_eq ?_)
  rw [imaginary,zero_div,neg_zero,weight_zero,one_mul,mul_one]

/-- Multiplication by a conserved matrix commutes with the dynamics. -/
lemma rightMul_motion {Y : Matrix ι ι ℂ} (hc : Commute H Y) (t : ℝ) :
    rightMul Y * motion H t = motion H t * rightMul Y := by
  ext1 v
  obtain ⟨Z,rfl⟩ := hsEquiv.surjective v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,motion_hs,rightMul_hs,rightMul_hs,motion_hs,evo_mul,
    evo_of_commute hc]

lemma rightMul_perSite {Y : Matrix ι ι ℂ} (hc : Commute H Y) (L : ℝ) (Z : Matrix ι ι ℂ) :
    rightMul Y (perSite H β L Z) = perSite H β L (Z*Y) := by
  rw [perSite,perSite,map_smul]
  change _ • rightMul Y (hsEquiv (Z * weight H (β/2))) = _ • hsEquiv (Z * Y * weight H (β/2))
  rw [rightMul_hs,mul_assoc,(commute_weight H _ hc).eq,← mul_assoc]

variable [Nonempty ι]

/-- The error made when the charge is replaced by its cut-off in a Gibbs mean. The variance of the
charge is bounded in all tilts of size at most `2r`. -/
theorem clip_error (hH : Hᴴ = H) (hx : Xᴴ = X) (hc : Commute H X) (hz : (gibbs H β X).re = 0)
    (hΛ : 0 ≤ Λ) {r B : ℝ} (hr : 0 < r)
    (hv : ∀ s ∈ Icc (-(2*r)) (2*r), |(connected (tilt H β X s) 1 X X).re| ≤ B)
    (A : Matrix ι ι ℂ) : ‖gibbs H β (A*(X - clip Λ X))‖ ≤
      ‖A‖*(2/r*Real.exp ((4*B*r^2-r*Λ)/2)) := by
  have h₁ := gibbs_cauchy H Aᴴ (X - clip Λ X) β hH
  have h₂ : (X - clip Λ X)ᴴ = X - clip Λ X := by rw [conjTranspose_sub,hx,clip_herm]
  rw [conjTranspose_conjTranspose,h₂,← sq] at h₁
  have h₃ : (gibbs H β (A*Aᴴ)).re ≤ ‖A‖^2 := by
    refine (Complex.re_le_norm _).trans ((norm_gibbs_le _ _ _ hH).trans ?_)
    refine (norm_mul_le _ _).trans (le_of_eq ?_)
    rw [Matrix.l2_opNorm_conjTranspose,sq]
  have h₄ : (gibbs H β ((X - clip Λ X)^2)).re ≤ (2/r*Real.exp ((4*B*r^2-r*Λ)/2))^2 := by
    refine (clip_tail hH hx hΛ hr).trans ?_
    have h₅ := exponential_bound hH hx hc hz (by positivity : 0 ≤ 2*r) hv (s := 2*r)
      (by rw [abs_of_nonneg (by positivity)])
    have h₆ := exponential_bound hH hx hc hz (by positivity : 0 ≤ 2*r) hv (s := -(2*r))
      (by rw [abs_neg,abs_of_nonneg (by positivity)])
    rw [neg_smul,smul_neg,neg_neg] at h₆
    calc _ ≤ 2/r^2*Real.exp (-(r*Λ))*(Real.exp (B*(2*r)^2) + Real.exp (B*(2*r)^2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h₆ h₅) (by positivity)
      _ = 4/r^2*(Real.exp (-(r*Λ))*Real.exp (B*(2*r)^2)) := by ring
      _ = _ := by
        have h₇ : Real.exp ((4*B*r^2-r*Λ)/2)^2 = Real.exp (-(r*Λ) + B*(2*r)^2) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [mul_pow (2/r),h₇,← Real.exp_add,div_pow]
        norm_num
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow]
  refine h₁.trans (mul_le_mul h₃ h₄ ?_ (sq_nonneg _))
  have h₅ := gibbs_nonneg H (X - clip Λ X) β hH
  rw [h₂,← sq] at h₅
  exact h₅

/-- **The overlap of an observable with an integrated current through a conserved charge.** `P` is
the observable, `J` the current, and `U` the dynamics on the Gibbs Hilbert space. The change of
`P` and the integrated current are diffusive with the constants `b` and `b'` up to the time
`T = τ 2^N`. -/
theorem overlap_split (hH : Hᴴ = H) (hx : Xᴴ = X) (hc : Commute H X) (hz : (gibbs H β X).re = 0)
    (hΛ : 0 ≤ Λ) {r B : ℝ} (hr : 0 < r)
    (hv : ∀ s ∈ Icc (-(2*r)) (2*r), |(connected (tilt H β X s) 1 X X).re| ≤ B)
    (P J : Matrix ι ι ℂ) {b b' τ T : ℝ} (hb : 0 ≤ b) (hτ : 1 ≤ τ) (hτ' : τ ≤ 2) {N : ℕ}
    (hT : T = τ*2^N)
    (hq : ∀ u ∈ Icc (0:ℝ) T, ‖motion H u (perSite H β 1 P) - perSite H β 1 P‖^2 ≤ b*(1+u))
    (hw : ∀ u ∈ Icc (1:ℝ) T, ‖Scale.orbit (motion H) u (perSite H β 1 J)‖^2 ≤ b'*u)
    (hw₀ : ‖perSite H β 1 J‖^2 ≤ b') :
    ‖gibbs H β (Pᴴ*J*X)‖ ≤ Λ*((N+1)*(2*Real.sqrt (2*b*b')) + ‖perSite H β 1 P‖*
        (‖Scale.orbit (motion H) T (perSite H β 1 J)‖/T)) +
      ‖Pᴴ*J‖*(2/r*Real.exp ((4*B*r^2-r*Λ)/2)) := by
  have hs : gibbs H β (Pᴴ*J*X) = gibbs H β (Pᴴ*(J*clip Λ X)) +
      gibbs H β (Pᴴ*J*(X - clip Λ X)) := by
    rw [← gibbs_add]; congr 1; noncomm_ring
  rw [hs]
  refine (norm_add_le _ _).trans (add_le_add ?_ (clip_error hH hx hc hz hΛ hr hv _))
  have hcc : Commute H (clip Λ X) := clip_commute hc
  subst hT
  have h := Scale.overlap_bound_at (motion_group H hH) (rightMul_motion hcc)
    ((rightMul_norm _).trans (clip_norm hΛ)) hb hτ hτ' hq hw hw₀
  rw [rightMul_perSite hcc,inner_perSite _ _ _ hH one_pos,Complex.ofReal_one,div_one] at h
  exact h

end Kpz.ThermalHierarchy.Clip
