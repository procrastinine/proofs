import Kpz.Profile.ScatterGaugeZone
import Kpz.Profile.ScatterGaugeSize

/-!
# A target displacement with a rounding error

The actual displacement is the total signed auxiliary variance.
A small error in that total enters the same low-momentum estimate.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Gauge
open Scatter Cut Cut.Contact Optical Real

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {N T A : ℝ} {F G : ℝ × Ω → ℂ}

def offset (Y : ℝ) (p : ℝ × Ω) := Abel.phase (Y * p.1)

lemma offset_unimodular (Ω : Type*) [MeasurableSpace Ω] (Y : ℝ) :
    Unimodular (Ω := Ω) (offset Y) := by
  refine ⟨?_,fun _ => Abel.phase_norm _⟩
  unfold offset
  simp_rw [Abel.phase_exp]
  fun_prop

lemma offset_error {Y Z ε p : ℝ} (h : |Y-Z| ≤ ε)
    (hp : |p| ≤ 1) (κ : Kernel ℝ Ω) [IsMarkovKernel κ]
    (hF : Unimodular F) :
    fibreError κ F (offset Z) p ≤
      2*fibreError κ F (offset Y) p + 8*ε^2*Dk p^2 := by
  have he : |p| ≤ 2*Dk p := by
    have h₀ : |p|^3 ≤ |p| := pow_le_of_le_one (abs_nonneg _) hp (by decide)
    linarith only [h₀,abs_nonneg p,Dk_ge p (hp.trans (by norm_num))]
  have hx := (fibreError_integrable hF (offset_unimodular Ω Y) κ p).const_mul 2
  have hc := integrable_const (μ := κ p) (8*ε^2*Dk p^2)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hx.add hc) (.of_forall fun z => ?_)).trans_eq ?_
  · change ‖F (p,z)-offset Z (p,z)‖^2 ≤
      2*‖F (p,z)-offset Y (p,z)‖^2 + 8*ε^2*Dk p^2
    have hh : ‖offset Y (p,z)-offset Z (p,z)‖ ≤ ε*(2*Dk p) := by
      refine (Abel.phase_lipschitz (Y*p) (Z*p)).trans ?_
      rw [←sub_mul,abs_mul]
      exact mul_le_mul h he (abs_nonneg _) ((abs_nonneg _).trans h)
    have ht := (norm_sub_le_norm_sub_add_norm_sub (F (p,z)) (offset Y (p,z))
      (offset Z (p,z))).trans (add_le_add le_rfl hh)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
      sq_nonneg (‖F (p,z)-offset Y (p,z)‖-ε*(2*Dk p))]
  rw [integral_add' hx hc,integral_const_mul,integral_const,probReal_univ,one_smul]
  rfl

end Kpz.Profile.Gauge


namespace Kpz.Profile.Cut.Contact
open Gauge Scatter RectangleModule Optical Innovation Real

variable {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {D B ρ : ℝ} {x : Fin m → α → Mark d} {c : Fin m → α → ℝ}
  {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ)

namespace Scales

variable [IsMarkovKernel κ] {r : Fin m → α → ℤ} {U N T H ε Z : ℝ}

lemma multiplier_unimodular (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) :
    Unimodular (multiplier J x r) := by
  refine ⟨?_,multiplier_norm J x r⟩
  unfold multiplier
  refine Finset.measurable_prod _ (fun i _ => ?_)
  refine Finset.measurable_prod _ (fun j _ => ?_)
  exact (J.measurable.comp (measurable_id.prodMk (measurable_const (a := x i j)))).pow_const _

theorem cut_translation (hm : 1 ≤ m) (hn : 0 < N) (ht : 0 < T) (ht' : T ≤ N^2)
    (h : Scales x (weights x r) D (H*N^2/m) (1/(6*m))) (hu : 0 ≤ U)
    (hw : ∀ i j, markDenom (x i j) ≤ U)
    (ha : |amount x r - Z*N^2| ≤ ε*N^2) (k : Fin n)
    (A : JointRows hS (S.V.T k) (normalizedProbe (S.V.T k)) κ) :
    let F := multiplier A x r
    let G := Gauge.offset (Ω := Ω) (Z*N^2)
    Integrable (cutDensity F G) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ F G ≤
      2*(2*macroError d n D H (1/m) (U/N^2) (1/N^2) T + 8*ε^2)*T + 16/T := by
  intro F G
  have hF : Unimodular F := multiplier_unimodular A _ _
  have hG : Unimodular G := offset_unimodular _ _
  have hq : 0 ≤ macroError d n D H (1/m) (U/N^2) (1/N^2) T := by
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < N^4)
    rw [←quadratic_scaled hm hn]
    exact quadratic_nonneg h.size h.mass h.ratio hu
  apply cutError hF hG ht hn (by positivity)
  filter_upwards [h.integer_product hu hw k A] with p hp hp'
  have h₁ := hp'.trans ((div_le_one (by positivity : 0 < N^2)).mpr ht')
  have h₂ := (hp h₁).trans (quadratic_bound hp' ((div_le_one (by positivity : 0 < N^2)).mpr ht'))
  rw [quadratic_scaled hm hn] at h₂
  refine (offset_error ha h₁ κ hF).trans ?_
  change fibreError κ F (Gauge.offset (amount x r)) p ≤ _ at h₂
  linarith only [h₂]

end Scales
end Kpz.Profile.Cut.Contact
