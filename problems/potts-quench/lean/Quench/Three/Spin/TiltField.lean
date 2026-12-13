module

public import Quench.Three.Spin.FieldScale

/-!
# Summing the point estimates for a field of bounded total strength
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

open Kubo

/-- The total variation is summed over sites and colours. -/
def fieldSize (g : Fin n → Colour → ℝ) := ∑ j, ∑ a, |g j a|

theorem AxisBounded.calibrate (h : AxisBounded n β b M R) (hb : 0 < b)
    {d b' : ℝ} (hd : 0 < d) (hb' : d*b ≤ b') (hr : 0 ≤ R) :
    AxisBounded n β b' M (R*d) := by
  intro j a
  have h₀ := (mul_pos hd hb).trans_le hb'
  have h₁ : R*d * |b/b'| ≤ R := by
    rw [abs_of_pos (by positivity : 0 < b/b'),mul_div_assoc',div_le_iff₀ h₀,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb' hr
  have h₂ := (h j a).scale h₁
  rw [smul_smul,show b/b'*b⁻¹ = b'⁻¹ by field_simp] at h₂
  exact h₂

theorem axis_size : √2 / 3 ≤ 1 := by
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem spin_size (hv : FK.spinVariance f = 1) : ∑ a, |f a| ≤ 6 := by
  have he (i : Colour) : |f i| ≤ 2 := by
    have hh := RowSpectrum.unit_spin_bound hv i
    norm_num [q,Colour] at hh
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  exact (sum_le_sum (s := univ) (fun i _ => he i)).trans (by norm_num [Colour])

theorem AxisBounded.detector (h : AxisBounded n β b M R) (hm : 0 < M) (hr : 0 ≤ R)
    (hf : ∑ a, f a = 0) (hv : FK.spinVariance f = 1) (j : Fin n)
    (hs : 0 ≤ s) (hk : s*6 ≤ R) :
    BoundedTilt (M * trace (heatMatrix Colour n β)) (exponent Colour n β)
      (b⁻¹ • Kubo.embed X (Twist.site j f)) s := by
  have he : (∑ a, |√2 / 3 * f a|) ≤ 6 := by
    refine (sum_le_sum (fun a _ => ?_)).trans (spin_size hv)
    rw [abs_mul,abs_of_pos (by positivity : 0 < √2/3)]
    exact mul_le_of_le_one_left (abs_nonneg _) axis_size
  have hh := BoundedTilt.sum (mul_pos hm (partition_pos Colour n β)) hr
    (h j) ((mul_le_mul_of_nonneg_left he hs).trans hk)
  rw [← axis_site hf j,map_sum,Finset.smul_sum]
  convert hh using 1
  exact sum_congr rfl fun a _ => by rw [map_smul,smul_comm]

variable [NeZero n]

theorem AxisBounded.field (h : AxisBounded n β b M R) (hm : 0 < M) (hr : 0 ≤ R)
    (hg : ∀ j, ∑ a, g j a = 0) {c : ℝ}
    (hs : 0 ≤ s) (hk : s*(|c| * fieldSize g) ≤ R) :
    BoundedTilt (M * trace (heatMatrix Colour n β)) (exponent Colour n β)
      ((c*b⁻¹) • Kubo.embed X (spinField g)) s := by
  let p (d : Fin n × Colour) := c * (√2 / 3 * g d.1 d.2)
  have hp : (∑ d, |p d|) ≤ |c| * fieldSize g := by
    rw [fieldSize,Fintype.sum_prod_type,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    dsimp only [p]
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < √2/3)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) axis_size) (abs_nonneg _)
  have hh := BoundedTilt.sum (mul_pos hm (partition_pos Colour n β)) hr
    (fun d : Fin n × Colour => h d.1 d.2) ((mul_le_mul_of_nonneg_left hp hs).trans hk)
  rw [Fintype.sum_prod_type] at hh
  rw [spinField,map_sum,Finset.smul_sum]
  convert hh using 1
  refine sum_congr rfl fun j _ => ?_
  rw [← axis_site (hg j) j,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [map_smul,p,smul_smul]
  rw [mul_right_comm]

end Quench.Potts.Three.Magnetic
end
