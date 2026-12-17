import Kpz.YangianRange.RowFormal
import Kpz.Yangian.RootIdentity
import Kpz.YangianEnergy.Local
import Kpz.ThermalState.Gibbs

/-!
# Conservation from the variation of a row

Differentiating the interior test requires the zeroth order identity
for one additional observable. Moving a commutator onto that test
leaves a single commutator of the two generators. This avoids any
translation formula for the varied interaction.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.Range.Row

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Periodic
open scoped Matrix.Norms.Operator

variable {M : ℝ → Mat ι} {F O B : Mat ι}

def generator (M : ℝ → Mat ι) := Complex.I • ((M 0)ᴴ * deriv M 0)

lemma sweep_deriv (hm : Smooth M) (hu : ∀ u, M u * (M u)ᴴ = 1) (O : Mat ι) :
    HasDerivAt (fun u => sweep (M u) O) (Complex.I • adM (generator M) (sweep (M 0) O)) 0 := by
  have ha := smooth_diff hm 0
  have hb := smooth_diff (smooth_star hm) 0
  have hz : HasDerivAt (fun t => M t * (M t)ᴴ) 0 0 := by
    rw [funext hu]
    exact hasDerivAt_const _ _
  have hc := hz.unique (ha.mul hb)
  have he : deriv (fun t => (M t)ᴴ) 0 = -((M 0)ᴴ * deriv M 0 * (M 0)ᴴ) := by
    have hh := congrArg (fun X => (M 0)ᴴ * X) hc.symm
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.mp (hu 0), one_mul,
      mul_zero] at hh
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  have hs := (hb.mul_const O).mul ha
  rw [he] at hs
  convert hs using 1 <;> try rfl
  rw [generator, sweep, ad_smul_left, smul_smul, Complex.I_mul_I, neg_one_smul,
    ad_apply, neg_sub, mul_assoc _ (M 0) ((M 0)ᴴ * deriv M 0), ← mul_assoc (M 0) (M 0)ᴴ,
    hu, one_mul]
  simp only [neg_mul, mul_assoc, sub_eq_neg_add]

lemma differentiate (h : ∀ t, Weak (M t) F O B) (hm : Smooth M)
    (hu : ∀ u, M u * (M u)ᴴ = 1) :
    trace (B * (adM F (adM (generator M) (sweep (M 0) O)) -
      adM (generator M) (sweep (M 0) (adM F O)))) = 0 := by
  have h₁ := sweep_deriv hm hu O
  have h₂ := sweep_deriv hm hu (adM F O)
  have hd := (Kpz.ThermalState.hasDerivAt_trace
    ((((h₁.const_mul F).sub (h₁.mul_const F)).sub h₂).const_mul B)).deriv
  change deriv (fun t => trace (B * (adM F (sweep (M t) O) - sweep (M t) (adM F O)))) 0 =
    _ at hd
  unfold Weak at h
  rw [funext h, deriv_const] at hd
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub, mul_smul_comm, trace_smul,
    smul_eq_mul] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left Complex.I_ne_zero

theorem conservation (hm : Smooth M) (hu : ∀ u, M u * (M u)ᴴ = 1)
    (h : ∀ t, Weak (M t) F O B)
    (h' : Weak (M 0) F O (adM (generator M) B)) :
    trace (B * adM (adM F (generator M)) (sweep (M 0) O)) = 0 := by
  have hd := differentiate h hm hu
  have hj (X Y Z : Mat ι) :
      adM (adM X Y) Z = adM X (adM Y Z) - adM Y (adM X Z) := by
    simp only [ad_apply]
    noncomm_ring
  have he (X Y Z : Mat ι) : trace (adM X Y * Z) = -trace (Y * adM X Z) := by
    rw [ad_apply, ad_apply, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub,
      mul_assoc, mul_assoc, trace_mul_comm X, mul_assoc]
  unfold Weak at h'
  rw [he, neg_eq_zero, map_sub, mul_sub, trace_sub, sub_eq_zero] at h'
  rw [hj, mul_sub, trace_sub, h', ← trace_sub, ← mul_sub]
  exact hd

end Kpz.Yangian.Range.Row
