import Kpz.ThermalPressure.Finite

/-!
# The exact trace contraction survives the half-chain limit
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


variable {η θ : Bond d} {r C : ℝ} {z : ℂ}

def quad (η θ : Bond d) (z : ℂ) (X Y : Term α d) :=
  secondCoeff (test η θ z X Y)

def bare (η θ : Bond d) (z : ℂ) (X Y : One d) :=
  quad η θ z (siteHom Unit _ X) (siteHom Unit _ Y)

lemma secondCoeff_eq (f : ℂ → ℂ) :
    secondCoeff f = (2:ℂ)⁻¹ * iteratedDeriv 2 f 0 := by
  simp only [secondCoeff,smul_eq_mul,iteratedDeriv_succ,iteratedDeriv_zero]

namespace Disk

variable (h : Disk η θ r C) (hz : z ∈ ball (0:ℂ) r)

include h hz

lemma test_zero (X Y : Term α d) : test η θ z X Y 0 = 1 := by
  have ht := h.test_deriv hz X Y 0
  simp only [iteratedDeriv_zero] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.free] with n hn
  exact (sample_one η θ z (hn _ hz) X Y).symm

lemma test_traceless {X Y : Term α d} (hx : ptrA X = 0) (hy : ptrA Y = 0) :
    deriv (test η θ z X Y) 0 = 0 := by
  have ht := h.test_deriv hz X Y 1
  simp only [iteratedDeriv_one] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n =>
    (sample_traceless η θ z hx hy n).symm)

lemma quad_limit (X Y : Term α d) :
    Tendsto (fun n => secondCoeff (sample η θ z X Y n)) atTop
      (𝓝 (quad η θ z X Y)) := by
  simp only [quad,secondCoeff_eq]
  exact (h.test_deriv hz X Y 2).const_mul _

lemma quad_scale (X Y : Term α d) (x : ℂ) :
    quad η θ z (x • X) (x • Y) = x^2 * quad η θ z X Y := by
  refine tendsto_nhds_unique (h.quad_limit hz _ _) (((h.quad_limit hz X Y).const_mul (x^2)).congr ?_)
  intro n
  have he : sample η θ z (x • X) (x • Y) n = fun w => sample η θ z X Y n (x*w) := by
    funext w
    simp only [sample,smul_smul,mul_comm x w]
  rw [he,secondCoeff_eq,secondCoeff_eq,iteratedDeriv_comp_const_mul
      (sample_diff η θ z X Y n).contDiff]
  simp only [mul_zero]
  ring

lemma quad_tensor {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → Mat α} {u : ℂ}
    (ht : ∀ i j, ntr (T i * T j) = if i = j then u else 0)
    (X Y : ι → One d) :
    quad η θ z (coupled T X) (coupled T Y) = u * ∑ i, bare η θ z (X i) (Y i) := by
  have hg := (tendsto_finsetSum Finset.univ fun i _ =>
    h.quad_limit hz (siteHom Unit _ (X i)) (siteHom Unit _ (Y i))).const_mul u
  exact tendsto_nhds_unique (h.quad_limit hz _ _)
    (hg.congr fun n => (sample_tensor η θ z ht X Y n).symm)

end Disk

end Kpz.ThermalPressure
