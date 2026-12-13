import Kpz.Profile.ScatterGaugeFundamental

/-!
# The displacement error in macroscopic units

The displacement scales as N squared. With m separated groups of
comparable mass, the error on bounded momenta is controlled by 1/m
and the largest squared radius in these units.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation Real

variable {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {D B ρ : ℝ} {x : Fin m → α → Mark d} {c : Fin m → α → ℝ}
  {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ)

namespace Scales

def quadratic (d n m : ℕ) (D B ρ U t : ℝ) :=
  12*d*D*U*(m*B)+128*π*(m*B^2*(D+6*m*ρ)*n) +
    8*(m*B*U*t)^2 + 16*(m*B*t)^2

variable {U p t : ℝ}

lemma quadratic_nonneg (hd : 0 ≤ D) (hb : 0 ≤ B) (hr : 0 < ρ) (hu : 0 ≤ U) :
    0 ≤ quadratic d n m D B ρ U t := by unfold quadratic;positivity

theorem quadratic_bound (hp : |p| ≤ t) (ht : t ≤ 1) :
    translationError d n m D B ρ U p ≤ quadratic d n m D B ρ U t * Dk p^2 := by
  have hx := Dk_nonneg p
  have h₁ : Dk p^2 ≤ t^2 := pow_le_pow_left₀ hx ((Dk_le_abs p).trans hp) _
  have h₂ : p^2 ≤ 4 * Dk p ^ 2 := by
    have he := hp.trans ht
    have hz : |p| ≤ 2 * Dk p := by
      have h₀ : |p|^3 ≤ |p| := pow_le_of_le_one (abs_nonneg _) he (by decide)
      linarith only [h₀,abs_nonneg p,Dk_ge p (he.trans (by norm_num))]
    nlinarith [sq_abs p, abs_nonneg p]
  have h₃ : p^2 ≤ t^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp _
  have h₄ : (m*B*U*Dk p^2)^2 ≤ (m*B*U*t)^2 * Dk p^2 := by
    convert mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (m*B*U))) (sq_nonneg (Dk p)) using 1 <;> ring
  have h₅ : (m*B*p^2)^2 ≤ 4*(m*B*t)^2 * Dk p^2 := by
    convert mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₃ (sq_nonneg p) (by positivity))
      (sq_nonneg (m*B)) using 1 <;> ring
  unfold translationError quadratic
  linarith only [h₄,h₅]

def macroError (d n : ℕ) (D H μ σ u T : ℝ) :=
  12*d*D*σ*H + 128*π*(H^2*μ*(D+1)*n) + 8*(H*σ*T)^2 + 16*(H*u*T)^2

theorem quadratic_scaled {H N T : ℝ} (hm : 1 ≤ m) (hn : 0 < N) :
    quadratic d n m D (H*N^2/m) (1/(6*m)) U (T/N^2) =
      macroError d n D H (1/m) (U/N^2) (1/N^2) T * N^4 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  unfold quadratic macroError
  field_simp

end Scales
end Kpz.Profile.Cut.Contact
