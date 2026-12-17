import Kpz.YangianCorrected.RotationPencil
import Kpz.YangianCorrected.PairControl

/-!
# An analytic exchange estimate with uniform coefficients
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Rotation

open Fundamental Fundamental.Braid PowerSeries Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {s p : ℕ} {z : ℂ} {K D b : ℝ}
open Metric


theorem affine_jet (a b : A) (n : ℕ) :
    Jet n (fun z => a + z • b) (pencil a b) := by
  have ht : Jet.times X b = X * C b := by
    ext k
    cases k with
    | zero => simp [Jet.times]
    | succ k =>
      rw [Jet.times,coeff_mk,coeff_succ_X_mul,coeff_C,coeff_X]
      by_cases h : k = 0 <;> simp [h]
  simpa only [ht,pencil] using
    (Jet.const a).add (Jet.times_const (Jet.variable_jet n) b)

theorem pencil_estimate {P : PowerSeries A} {U : ℂ → A} {a v w : A}
    (hs : 0 < s) (hb : 0 < b) (hb' : b ≤ 1)
    (he : pencil a v * P = P * pencil a w)
    (hu : DifferentiableOn ℂ U (ball 0 b)) (hj : Jet (Doublet.order p s) U P)
    (hD : 0 ≤ D) (hg : ∀ t : ℂ, ‖t‖ < b → ‖U t‖ ≤ D)
    (ha : ‖a‖ ≤ K) (hv : ‖v‖ ≤ K) (hw : ‖w‖ ≤ K) (hz : ‖z‖ ≤ b/2) :
    ‖(a + z • v)*U z - U z*(a + z • w)‖ ≤ 4*D*K/(s:ℝ)^p := by
  have hi := (affine_jet a v _).mul hj
  rw [he] at hi
  have hn := hj.mul (affine_jet a w _)
  have hc := (norm_nonneg _).trans ha
  refine Doublet.small_defect (f:=fun t => (a + t • v)*U t - U t*(a + t • w))
    hb (by positivity) hs (by fun_prop) (sub_eq_zero.mpr (hi.initial.trans hn.initial.symm))
    ?_ (hi.cancel hn) hz
  intro t ht
  have h (x : A) (hx : ‖x‖ ≤ K) : ‖a + t • x‖ ≤ K + K := by
    refine (norm_add_le ..).trans (add_le_add ha ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht.le.trans hb')).trans hx
  exact (norm_sub_le ..).trans ((add_le_add
    ((norm_mul_le ..).trans (mul_le_mul (h v hv) (hg t ht) (norm_nonneg _) (by positivity)))
    ((norm_mul_le ..).trans (mul_le_mul (hg t ht) (h w hw) (norm_nonneg _) hD))).trans_eq
      (by ring))

omit [NormedAlgebra ℂ A] in
lemma cross_norm (x y : Cartesian A) (i : Fin 3) :
    ‖cross x y i‖ ≤ 2*‖x‖*‖y‖ := by
  have h (a b : Fin 3) : ‖x a * y b‖ ≤ ‖x‖*‖y‖ :=
    (norm_mul_le ..).trans (mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
      (norm_nonneg _) (norm_nonneg _))
  rw [two_mul,add_mul]
  fin_cases i <;> exact (norm_sub_le ..).trans (add_le_add (h _ _) (h _ _))

omit [NormedAlgebra ℂ A] in
lemma cross_bound (x y : Cartesian A) :
    ‖cross x y‖ ≤ 2*‖x‖*‖y‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr (cross_norm x y)

variable {α : Type} [Fintype α] [DecidableEq α]

lemma jointAux_norm (α : Type) [Fintype α] [DecidableEq α] (hs : 0 < s) :
    ‖jointAux α s‖ ≤ (s:ℝ) := by
  have hh : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (Pair.norm_aux _).trans ((Pair.norm_spin s i).trans (by linarith))

lemma jointQ_norm (s : ℕ) (Q : Cartesian (Mat α)) : ‖jointQ s Q‖ ≤ ‖Q‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Pair.norm_site _).trans (norm_le_pi_norm Q i)

lemma pencil_direction {a c : A} (hs : 0 < s) (hK : 0 ≤ K)
    (ha : ‖a‖ ≤ 2 * s * K) (hc : ‖c‖ ≤ K) :
    ‖(s:ℂ)⁻¹ • (a - c)‖ ≤ 3*K ∧ ‖(s:ℂ)⁻¹ • (-(c+a))‖ ≤ 3*K := by
  have hh : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  rw [norm_smul,norm_smul,norm_neg,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact ⟨(norm_sub_le ..).trans ((add_le_add ha hc).trans (by nlinarith)),
    (norm_add_le ..).trans ((add_le_add hc ha).trans (by nlinarith))⟩

def equation (s : ℕ) (T Q Z : Cartesian A) (U : A) (z : ℂ) (i : Fin 3) :=
  (Q i + z • ((s:ℂ)⁻¹ • (cross T Q i - Z i))) * U -
    U * (Q i + z • ((s:ℂ)⁻¹ • (-(Z i + cross T Q i))))

theorem small_equation {M : ℕ → Block (Mat α)}
    {Q Z : Cartesian (Mat α)} {U : ℂ → PairM (SymIdx 2 s) α} {E : ℝ}
    (hm : Solution (basis Q) (-double Z) M) (hQ : ‖Q‖ ≤ K) (hZ : ‖Z‖ ≤ K)
    (hu : Approximation M p s E U) (hb : 0 < b) (hb' : b ≤ 1/2)
    (hD : 0 ≤ D) (hg : ∀ t : ℂ, ‖t‖ < b → ‖U t‖ ≤ D)
    (hz : ‖z‖ ≤ b/2) (i : Fin 3) :
    ‖equation s (jointAux α s) (jointQ s Q) (jointQ s Z) (U z) z i‖ ≤
      4*D*(3*K)/(s:ℝ)^p := by
  have hs := hu.controlled.size
  have hq := (jointQ_norm s Q).trans hQ
  have hK := (norm_nonneg _).trans hQ
  have he := pencil_direction hs hK ((cross_norm (jointAux α s) (jointQ s Q) i).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (jointAux_norm α hs) (by norm_num)) hq
      (norm_nonneg _) (by positivity)))
    ((norm_le_pi_norm (jointQ s Z) i).trans ((jointQ_norm _ _).trans hZ))
  exact pencil_estimate hs hb (by linarith) (exchanges hs hm i)
    (hu.differentiable.mono (ball_subset_ball hb')) hu.formal hD hg
    ((norm_le_pi_norm _ _).trans (hq.trans (by linarith))) he.1 he.2 hz

end Kpz.Yangian.Corrected.Symmetric.Rotation

