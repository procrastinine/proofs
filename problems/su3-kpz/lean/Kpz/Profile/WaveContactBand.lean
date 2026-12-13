import Kpz.Profile.WaveContactTest

/-!
# The momentum band for the comparison with a cut

All eligible widths exceed the number of colours. The translated
rows are tested on rapidity windows of radius at most the cube of
the scale, with the same fractional strip height for every width.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace Smear

variable {e N k M : ℝ}

omit [NeZero d] in
lemma scale_size {m : ℕ} (h₀ : 168 ≤ m) (hd : 2 ≤ d) (he : 0 < e) (he' : e ≤ 1/(16*d))
    (hN : (2*d/e)^m ≤ N) :
    10^8 ≤ N ∧ d ≤ e*N/2 ∧ e⁻¹^168 ≤ N ∧ 4000*e⁻¹^21 ≤ √N := by
  let a := 2*d/e
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by linarith
  have h₁ := (le_div_iff₀ (by positivity : 0 < 16*(d:ℝ))).mp he'
  have ha : 128 ≤ a := by
    unfold a
    rw [le_div_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_left hd' he.le]
  have hp : 1 ≤ a := by linarith
  have hu : e⁻¹ ≤ a := by
    unfold a
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) he.le
  have hw (j : ℕ) (hj : j ≤ m) : a^j ≤ N :=
    (pow_le_pow_right₀ hp hj).trans hN
  refine ⟨?_,?_,(pow_le_pow_left₀ (by positivity) hu 168).trans (hw 168 h₀),?_⟩
  · exact (show (10:ℝ)^8 ≤ 128^4 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) ha 4).trans (hw 4 (by omega)))
  · have hh : 2*d ≤ N*e :=
      (div_le_iff₀ he).mp (show a ≤ N by simpa using hw 1 (by omega))
    linarith
  have hh : 4000 ≤ a^2 := by nlinarith
  refine (mul_le_mul hh (pow_le_pow_left₀ (by positivity) hu 21)
    (by positivity) (sq_nonneg _)).trans ?_
  rw [← pow_add]
  exact Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hw _ (by omega))

lemma band_radius (hn : 10^8 ≤ N) (hk : 1/(2*N^3) ≤ |k|) (hk' : |k| ≤ 1) :
    (fusionRadius N (Dk k):ℝ) ≤ N^3 := by
  have h : 0 < N := by linarith
  apply radius_band h
  have hb : |k|^3 ≤ |k| := pow_le_of_le_one (abs_nonneg k) hk' (by decide)
  have hs := Dk_ge k (by linarith)
  rw [show 1/(4*N^3) = 1/(2*N^3)/2 by field_simp; ring]
  linarith [abs_nonneg k]

lemma band_argument (hn : 10^8 ≤ N) (_he : 0 < e) (he' : 4000*e⁻¹^21 ≤ √N)
    (hM : M ≤ √N) (hk : |k| ≤ M/N^2)
    {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ N/e^21) :
    Dk k*(s+3) ≤ 1/1000 := by
  have h : 0 < N := by linarith
  have hx := ((Dk_le_abs k).trans hk).trans (div_le_div_of_nonneg_right hM (sq_nonneg _))
  have hu : s+3 ≤ 4*N*e⁻¹^21 := by
    rw [inv_pow,← div_eq_mul_inv,mul_div_assoc]
    linarith
  calc
    _ ≤ √N/N^2 * (4*N*e⁻¹^21) := mul_le_mul hx hu (by positivity) (by positivity)
    _ ≤ √N/N^2 * (4*N*(√N/4000)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by positivity)
    _ = _ := by
      field_simp
      nlinarith [Real.sq_sqrt h.le]

end Smear

namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation) [IsMarkovKernel κ]

open Smear

theorem fusion_band (hJ : J.Physical) (hq : trace q = 0) {m : ℕ} {e N M : ℝ}
    (hm : 168 ≤ m) (he : 0 < e) (he' : e ≤ 1/(16*d)) (hN : (2*d/e)^m ≤ N)
    (hM : M ≤ 1/e) :
    ∀ᵐ k ∂brillouin, e^16/(2*N^2) ≤ |k| → |k| ≤ M/N^2 →
      (fusionRadius N (Dk k):ℝ) ≤ N^3 ∧
      ∀ i : RowIndex d, e*N/2 ≤ (i.2:ℝ)+1 → (i.2:ℝ)+1 ≤ N/e^21 →
    ∀ (j : Fin 2) (x : ℝ) (Z : Ω → ℂ), Measurable Z → (∀ z, ‖Z z‖ ≤ 1) →
      let t := 1-(N⁻¹)^400
      let g := fun u => Jet.Strip.density j t (u-x) *
        (∫ z, (Z z * (A.pairPhase (k,z) i u t - A.fused (k,z) i u)).im ∂κ k)
      Integrable g ∧ |∫ u, g u| ≤ 10^12 * (1+x^2) * ((N⁻¹)^12+Dk k^2) := by
  obtain ⟨hn,hde,hg,hu⟩ := scale_size hm S.two_le he he' hN
  filter_upwards [A.fusion_test hJ hq hn] with k h hk hk'
  have hp : 1 ≤ N := by linarith
  have hei : 1 ≤ e⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ he]
    have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
    have := (le_div_iff₀ (by positivity : 0 < 16*(d:ℝ))).mp he'
    linarith only [this,he,mul_le_mul_of_nonneg_left hd he.le]
  have hg' : e⁻¹^16 ≤ N := (pow_le_pow_right₀ hei (by decide : 16 ≤ 168)).trans hg
  have hk₀ : 1/(2*N^3) ≤ |k| := by
    refine le_trans ?_ hk
    rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)] at hg'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hg' (sq_nonneg N)]
  have hM : M ≤ √N := hM.trans (by
    rw [one_div]
    have hm := le_self_pow₀ hei (by decide : 21 ≠ 0)
    linarith)
  have h₁ : √N ≤ N := Real.sqrt_le_iff.mpr ⟨by linarith only [hp],by nlinarith only [hp]⟩
  have hk₁ : |k| ≤ 1 := hk'.trans ((div_le_one (by positivity : 0 < N^2)).mpr
    (hM.trans (h₁.trans (by nlinarith only [hp]))))
  refine ⟨band_radius hn hk₀ hk₁,?_⟩
  intro i hs hs'
  have hd : d ≤ i.2+1 := by exact_mod_cast hde.trans hs
  have hb : ((i.2:ℝ)+1)^8 ≤ N^9 := calc
    _ ≤ (N/e^21)^8 := by gcongr
    _ = N^8 * e⁻¹^168 := by rw [div_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
    _ ≤ N^8*N := by gcongr
    _ = _ := by ring
  exact h i hd hb (band_argument hn he hu hM hk' (by simp) hs')


end Continuation
end JointRows
end Kpz.Profile.Cut
