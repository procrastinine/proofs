module

public import Squeezing.WeightedTorqueFields

@[expose] public section

/-!
# Bounds for arrays of field operators

An array has bound a when it maps the quadratic form of the fields
into the sum of squared Hilbert norms with norm at most a. Multiplying
its rows on the left by uniformly bounded operators preserves this
estimate, as does mixing the rows by a matrix with bounded row and
column sums.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

variable {F G : Fin N → Op N}

structure ArrayBound (W : Mat N) (F : Fin N → Op N) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  estimate : ∀ v : Space N, (∑ i, ‖F i v‖^2) ≤ a^2*fieldForm W v

theorem field_array (W : Mat N) (ha : Axis A) :
    ArrayBound W (fun i => row A (W i)) 1 :=
  ⟨zero_le_one,fun v => by simpa only [one_pow,one_mul] using form_row W ha v⟩

theorem diag_array (h : Profile W) (ha : 0 ≤ a) (hF : ∀ i, ‖F i‖ ≤ a) :
    ArrayBound W (fun i => (W i i:ℂ) • F i) a := by
  refine ⟨ha,fun v => ?_⟩
  refine le_trans (b:=∑ i, (W i i)^2 * (a^2 * ‖v‖^2)) (sum_le_sum fun i _ => ?_) ?_
  · rw [smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,←mul_pow a ‖v‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (((F i).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _))) 2)
      (sq_nonneg _)
  rw [←sum_mul]
  exact (mul_le_of_le_one_left (by positivity) h.diagonal).trans
    (mul_le_mul_of_nonneg_left (form_norm W v) (sq_nonneg a))

theorem mix_square (x : Fin N → ℝ) (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hb : ∑ i, p i ≤ 2) :
    (∑ i, p i*x i)^2 ≤ 2*(∑ i, p i*x i^2) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (p i))
    (fun i => Real.sqrt (p i)*x i)
  simp only [←mul_assoc,←sq,mul_pow,Real.sq_sqrt (hp _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hb
    (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)))

def mixRows (W : Mat N) (F : Fin N → Op N) (i : Fin N) :=
  ∑ j, (W i j:ℂ) • F j

namespace ArrayBound

theorem mono (hf : ArrayBound W F a) (hab : a ≤ b) : ArrayBound W F b :=
  ⟨hf.nonneg.trans hab,fun v => (hf.estimate v).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf.nonneg hab _) (form_nonneg W v))⟩

theorem pair (hf : ArrayBound W F a) (hg : ArrayBound W G b) (u v : Space N) :
    (∑ i, ‖F i u‖*‖G i v‖) ≤ a*b*((fieldForm W u+fieldForm W v)/2) := by
  have hu := form_nonneg W u
  have hv := form_nonneg W v
  have ha := hf.nonneg
  have hb := hg.nonneg
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => by positivity) (by positivity)).mp
  refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖F i u‖) (fun i => ‖G i v‖)).trans ?_
  refine (mul_le_mul (hf.estimate u) (hg.estimate v)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  linarith only [mul_nonneg (sq_nonneg (a*b)) (sq_nonneg (fieldForm W u-fieldForm W v))]

theorem add (hf : ArrayBound W F a) (hg : ArrayBound W G b) :
    ArrayBound W (fun i => F i + G i) (a+b) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,fun v => ?_⟩
  refine le_trans (b:=∑ i, (‖F i v‖+‖G i v‖)^2) (sum_le_sum fun i _ => ?_) ?_
  · rw [add_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
  simp only [add_sq,sum_add_distrib,mul_assoc (2:ℝ),←Finset.mul_sum]
  linarith only [hf.estimate v,hg.estimate v,hf.pair hg v v]

theorem scale (hf : ArrayBound W F a) (z : ℂ) :
    ArrayBound W (fun i => z • F i) (‖z‖*a) := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.nonneg,fun v => ?_⟩
  simp only [smul_apply,norm_smul,mul_pow,←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.estimate v) (sq_nonneg _)

theorem left (hf : ArrayBound W F a) (hb : 0 ≤ b) (hG : ∀ i, ‖G i‖ ≤ b) :
    ArrayBound W (fun i => G i * F i) (b*a) := by
  refine ⟨mul_nonneg hb hf.nonneg,fun v => ?_⟩
  refine le_trans (b:=∑ i, b^2 * ‖F i v‖^2) (sum_le_sum fun i _ => ?_) ?_
  · rw [mul_apply_eq_comp,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((G i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hG i) (norm_nonneg _))) _
  rw [←mul_sum,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.estimate v) (sq_nonneg _)

theorem mix (hf : ArrayBound W F a) (h : Profile W) :
    ArrayBound W (mixRows W F) (2*a) := by
  refine ⟨mul_nonneg (by norm_num) hf.nonneg,fun v => ?_⟩
  refine le_trans (b:=∑ i, (2:ℝ)*(∑ j, |W i j| * ‖F j v‖^2)) (sum_le_sum fun i _ => ?_) ?_
  · refine le_trans ?_ (mix_square (fun j => ‖F j v‖) (fun j => |W i j|)
      (fun _ => abs_nonneg _) (h.rows i))
    rw [mixRows,sum_apply]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ => by
      rw [smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs])
  rw [←mul_sum,sum_comm]
  have hh (j) : ∑ i, |W i j| ≤ 2 := by
    exact (sum_congr rfl fun i _ => congrArg abs (h.symm.apply j i)).le.trans (h.rows j)
  refine le_trans (b:=2*(∑ j, 2*‖F j v‖^2)) (mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => ?_) (by norm_num)) ?_
  · rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (hh j) (sq_nonneg _)
  rw [←mul_sum]
  linarith only [hf.estimate v]

end ArrayBound

end Squeezing.WeightedTorque
