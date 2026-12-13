import Kpz.Profile.ScatterGaugeShift
import Kpz.Profile.ScatterGreen

/-!
# Change of variables for the moving spectral parameter

In real width and rapidity coordinates the Möbius change is a
diffeomorphism of the open half-plane. The same formulas give the
Jacobian in both directions, with no choice of angular coordinates.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

namespace Shear

abbrev Place := ℝ × ℝ

def upper : Set Place := {p | 0 < p.1}

lemma measurable_upper : MeasurableSet upper := measurableSet_lt measurable_const measurable_fst

def square (p : Place) := p.2^2+p.1^2/4
def den (s : ℝ) (p : Place) := (1+s*p.2)^2 + (s*p.1/2)^2
def move (s : ℝ) (p : Place) := (p.1 / den s p,(p.2+s*square p)/den s p)

variable {p : Place}

lemma move_label (a : RowLabel) (s : ℝ) : move s (a.r,a.v) =
    ((moved a s).r,(moved a s).v) := rfl

lemma den_pos (s : ℝ) (hp : p ∈ upper) : 0 < den s p :=
  divisor_pos ⟨p.2,p.1,hp⟩ s

lemma move_mem (s : ℝ) (hp : p ∈ upper) : move s p ∈ upper :=
  div_pos hp (den_pos _ hp)

lemma den_eq (s : ℝ) (p : Place) : den s p = 1+2*s*p.2+s^2*square p := by
  unfold den square
  ring

lemma square_move (s : ℝ) (hp : p ∈ upper) : square (move s p) = square p / den s p := by
  have h := den_pos s hp
  simp only [move,square]
  field_simp
  unfold den
  ring

lemma den_move (s : ℝ) (hp : p ∈ upper) : den (-s) (move s p) = (den s p)⁻¹ := by
  rw [den_eq,square_move _ hp]
  have h := den_pos s hp
  simp only [move]
  field_simp
  rw [den_eq]
  ring

lemma undo (s : ℝ) (hp : p ∈ upper) : move (-s) (move s p) = p := by
  have h := den_pos s hp
  unfold move at *
  have he := den_move s hp
  have hf := square_move s hp
  unfold move at he hf
  simp only [he,hf,div_inv_eq_mul]
  field_simp
  ext <;> ring

lemma inj (s : ℝ) : InjOn (move s) upper :=
  fun _ hp _ hq he => (undo s hp).symm.trans ((congrArg (move (-s)) he).trans (undo s hq))

lemma full (s : ℝ) : move s '' upper = upper := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact move_mem s hq
  · intro hp
    exact ⟨_,move_mem (-s) hp,by simpa using undo (-s) hp⟩

def matrix (s : ℝ) (p : Place) : Place →L[ℝ] Place :=
  let a := ((1+s*p.2)^2-(s*p.1/2)^2)/den s p^2
  let b := 2*s*p.1*(1+s*p.2)/den s p^2
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![a,-b;b/4,a]).toContinuousLinearMap

set_option maxHeartbeats 900000 in
theorem derivative (s : ℝ) (hp : p ∈ upper) : HasFDerivAt (move s) (matrix s p) p := by
  have h := den_pos s hp
  have hx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hD := (((hy.const_mul s).const_add 1).pow 2).add
    (((hx.const_mul s).mul_const ((2:ℝ)⁻¹)).pow 2)
  have hQ := (hy.pow 2).add ((hx.pow 2).mul_const ((4:ℝ)⁻¹))
  have hi := (hasDerivAt_inv (show (1+s*p.2)^2+(s*p.1*(2:ℝ)⁻¹)^2 ≠ 0 by
    simpa only [den,div_eq_mul_inv] using h.ne')).comp_hasFDerivAt p hD
  have hv := (hx.mul hi).prodMk ((hy.add (hQ.const_mul s)).mul hi)
  unfold matrix
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! hv using 1
  simp only [den,div_eq_mul_inv] at h
  ext <;> simp [den,smul_eq_mul,div_eq_mul_inv] <;> field_simp <;> ring

lemma determinant (s : ℝ) (hp : p ∈ upper) : (matrix s p).det = (den s p^2)⁻¹ := by
  have h := den_pos s hp
  unfold matrix
  simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  field_simp
  unfold den
  ring

theorem substitute (s : ℝ) (g : Place → ℝ) :
    (∫ p in upper, g p) = ∫ p in upper, g (move s p) / den s p^2 := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume measurable_upper
    (fun p hp => (derivative s hp).hasFDerivWithinAt) (inj s) g
  rw [full] at h
  refine h.trans (setIntegral_congr_fun measurable_upper fun p hp => ?_)
  rw [determinant _ hp,abs_of_nonneg (by positivity),smul_eq_mul,div_eq_inv_mul]

end Shear
end Kpz.Profile.Gauge
