import Kpz.ThermalPressure.StripDecay
import Kpz.ThermalPressure.ChartKernel

/-!
# Mass of the contact and of the regular shifted difference
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet ThermalHierarchy
open ThermalState.Fusion (realPart)

lemma stripProfile_apply (c : Flows) (r : ℕ) (x : ℝ) :
    stripProfile c r x =
      ∑ j ∈ c.support, (c j*(-1:ℝ)^(j+r))*iteratedDeriv (j+r) strip x := by
  rw [stripProfile,Pi.smul_apply,smul_eq_mul,stripSource,iteratedDeriv_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_const_smul_field,smul_eq_mul,iteratedDeriv_eq_iterate,
      iteratedDeriv_eq_iterate,iteratedDeriv_eq_iterate, Nat.add_comm j r,
      Function.iterate_add_apply,pow_add]
    ring
  · intro j _
    exact (((strip_jet_smooth j).const_smul (c j*(-1:ℝ)^j)).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt

lemma stripProfile_integrable (c : Flows) (r : ℕ) :
    Integrable (stripProfile c r) := by
  rw [funext (stripProfile_apply c r)]
  exact integrable_finsetSum _ fun j _ => (strip_jet_integrable _).const_mul _

lemma stripProfile_mass (c : Flows) (r : ℕ) :
    (∫ x, stripProfile c r x) = if r = 0 then c 0/2 else 0 := by
  simp_rw [stripProfile_apply]
  rw [integral_finsetSum _ fun j _ => (strip_jet_integrable _).const_mul _]
  simp only [integral_const_mul,strip_jet_mass]
  cases r with
  | succ r => simp
  | zero =>
    simp only [Nat.add_zero,ite_true,mul_ite,mul_zero,Finset.sum_ite_eq',pow_zero,mul_one]
    split
    · ring
    next hn => rw [Finsupp.notMem_support_iff.mp hn,zero_div]

variable {site : RowIndex d} {F P : Family d} {J : ℂ} {c : Flows} {r : ℕ}

/-- The thermal version of the regular second difference on the real axis. -/
def regularDrift (P F : Family d) (r : ℕ) :=
  ThermalState.Fusion.realPart (greenDrift P (normalizedWeight F r))

theorem KernelIdentity.mass (hk : KernelIdentity site P F c r) (hw : WeightLaw P F r J)
    (i : RowIndex d) :
    Integrable (regularDrift P F r i) ∧
    (∫ x, regularDrift P F r i x) = if i = site ∧ r = 0 then -c 0 else 0 := by
  let U := normalizedWeight F r
  let G := hor (U-P*U) + ver (P*U)
  let W := if i = site then stripProfile c r else 0
  have hf : SmoothAxis U := (hw.smooth.jet _).smul _
  have hg : SmoothAxis (P * U) := fun i u => (hw.regular i u).mul (hf i u)
  have hi : AxisBound 2 (4+r) U := (hw.expansion.jet_bound hw.smooth r).smul _
  have he : ∀ j, Integrable (fun u : ℝ => U j u) := hi.integrable hf (by omega)
  have hu : Integrable (realPart U i) := (he i).re
  have hx : Integrable (realPart G i) :=
    integrable_incoming he ((hi.multiply hw.probability).integrable hg (by omega)) i
  have hy : Integrable W := by
    unfold W
    split
    · exact stripProfile_integrable _ _
    exact integrable_zero _ _ _
  have hz : regularDrift P F r i = fun x => realPart G i x - 2*realPart U i x := by
    funext x
    simp [regularDrift,greenDrift,sub_mul,one_mul,ThermalState.Fusion.realPart,G,U]
  have hh : Reproduces (realPart U i) (realPart G i) W := hk i
  have ht := hh.mass hx hy
  rw [hz,integral_sub hx (hu.const_mul _),integral_const_mul]
  refine ⟨hx.sub (hu.const_mul _),?_⟩
  rw [ht]
  unfold W
  split
  next hi' =>
    rw [stripProfile_mass]
    by_cases hr : r = 0 <;> simp only [hi',hr,and_self,ite_true,ite_false,true_and] <;> ring
  next hi' => simp [hi'];ring

end Kpz.ThermalPressure
