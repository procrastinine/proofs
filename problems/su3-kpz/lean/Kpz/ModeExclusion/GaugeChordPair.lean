import Kpz.ModeExclusion.GaugeSheetError
import Kpz.ModeExclusion.GaugeCarrier

/-!
# Stability of one modulated cell pair

An error in the time ratio is multiplied by a squared spatial chord.
A Cauchy estimate leaves only the original squared chord and the
quadratic costs of the rows. No integral of the inverse lattice
Laplacian alone is needed.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

open Shear

lemma weighted_error {x y X Y F H : ℂ} {g m : ℝ}
    (he : 0 < ε) (hx : ‖x-X‖ ≤ 2*g) (hy : ‖y-Y‖ ≤ 2*g)
    (hX : ‖X‖ = m) (hY : ‖Y‖ = m) (hF : ‖F‖ = 1) (hm : m ≤ 2) :
    |(conj x * y * F).re - (conj X * Y * H).re| ≤
      ε*m^2 + (4+8/ε) * (g^2 + ‖H-F‖^2) := by
  let b := ‖H-F‖
  have hp : 0 ≤ m := hX ▸ norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h₁ := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have h₂ := mul_le_mul_of_nonneg_right (add_le_add hx hy) hp
  have h₃ : m^2 * b ≤ 2*m*b :=
    mul_le_mul_of_nonneg_right (by nlinarith) hb
  have ha : 4*g^2 + 4*g*m + 2*m*b ≤ ε*m^2 + (4+8/ε)*(g^2+b^2) := by
    field_simp
    nlinarith only [sq_nonneg (ε*m - 4*g),sq_nonneg (ε*m - 2*b),sq_nonneg b,
      mul_nonneg he.le (sq_nonneg b)]
  rw [←Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [show conj x * y * F - conj X * Y * H =
      conj (x-X) * (y-Y) * F + conj (x-X) * Y * F +
      conj X * (y-Y) * F + conj X * Y * (F-H) by rw [map_sub]; ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  apply (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans
  simp only [norm_mul,Complex.norm_conj,hF,hX,hY,mul_one,norm_sub_rev F H]
  change _ + m*m*b ≤ _
  exact le_trans (by nlinarith only [h₁,h₂,h₃]) ha

private lemma unit_pow (a : ℝ) (n : ℕ) :
    (Angle.unit a)^n = Angle.unit (n*a) := by
  induction n with
  | zero => simp [Angle.unit]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,Angle.unit_add]

private lemma unit_bar (a : ℝ) : conj (Angle.unit a) = Angle.unit (-a) := by
  rw [Angle.unit,Angle.unit,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,neg_mul,mul_neg]

lemma edge_pair {a t : ℝ} (i k : Fin j) :
    (conj (edge i (Abel.phase a)) * edge k (Abel.phase a) * Angle.unit t).re =
      ‖Abel.phase a - 1‖^2 * Real.cos (((k:ℝ)-i)*a+t) := by
  have hp : Abel.phase a = Angle.unit (-a) := by rw [unit_abel,neg_neg]
  rw [edge_eq,edge_eq,map_mul]
  let z := Abel.phase a
  rw [show conj (z^(j-(i.val+1))) * conj (z-1) * (z^(j-(k.val+1))*(z-1)) *
      Angle.unit t = (z-1) * conj (z-1) * (conj (z^(j-(i.val+1))) *
        z^(j-(k.val+1)) * Angle.unit t) by ring]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul]
  unfold z
  rw [hp,unit_pow,unit_pow,unit_bar,← Angle.unit_add,← Angle.unit_add,
    Nat.cast_sub i.isLt,Nat.cast_sub k.isLt,Nat.cast_succ,Nat.cast_succ]
  rw [show -(((j:ℝ) - (i.val+1)) * -a) + ((j:ℝ) - (k.val+1)) * -a + t =
    ((k:ℝ)-i)*a+t by ring]
  simp only [Angle.unit,Complex.exp_ofReal_mul_I_re]

end Kpz.Profile.Gauge.Chain
