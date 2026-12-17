import Kpz.YangianCorrected.MarkedLocal
import Mathlib.Analysis.Complex.Liouville

/-!
# The end operators from the two logarithmic derivatives
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric Fundamental
variable [DecidableEq ι] {i : ι} {c : ℂ} {j : ℕ}

variable [Nonempty α] {b : ℝ} {x z : ℂ}
open Ring

lemma norm_difference_of_paths {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {D : ℝ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z, ‖z‖ ≤ 1 → ‖f z - g z‖ ≤ D) : ‖deriv f 0 - deriv g 0‖ ≤ D := by
  rw [← deriv_sub (hf 0) (hg 0),← div_one D]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    (hf.sub hg).diffContOnCl fun _ hz => h _ ?_
  exact (by simpa [Metric.mem_sphere] using hz : ‖_‖ = (1:ℝ)).le

def outgoing (F : Family ι (Mat α)) (t : Finset ι) (p s m n : ℕ) (x : ℂ) (i : ι) (c : ℂ) :=
  deriv (F.moved t p s m n x i c) 0 * inverse (F.model t p s m n x)

def incoming (F : Family ι (Mat α)) (t : Finset ι) (p s m n : ℕ) (x : ℂ) (i : ι) (c : ℂ) :=
  inverse (F.model t p s m n x) * deriv (F.moved t p s m n x i c) 0

theorem Tested.outgoing_local (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hx : ‖x‖ ≤ b/2)
    (hi : F.hi i ≤ F.lo i + 1) (hc : ‖c‖ ≤ 1)
    (hl : l ≤ m) (hm : m+2*p*r ≤ F.lo i) (hn : F.lo i < n) (hL : n-l ≤ L) :
    ‖F.outgoing t p s l n x i c - F.outgoing t p s m n x i c‖
      ≤ (8 + 480 * p) / (s:ℝ)^p := by
  have hu := F.moved_diff t p s l n x i c
  have hv := F.moved_diff t p s m n x i c
  unfold outgoing
  rw [← deriv_mul_const (hu 0),← deriv_mul_const (hv 0)]
  exact norm_difference_of_paths (hu.mul_const _) (hv.mul_const _)
    (fun _ hz => h.terminal_shift hw hR hs hx hi hc hz hl hm hn hL)

theorem Tested.incoming_local (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hx : ‖x‖ ≤ b/2)
    (hi : F.hi i ≤ F.lo i + 1) (hc : ‖c‖ ≤ 1)
    (hl : l ≤ F.lo i) (hm : F.hi i + 2*p*r ≤ m) (hn : m ≤ n) (hL : n-l ≤ L) :
    ‖F.incoming t p s l n x i c - F.incoming t p s l m x i c‖
      ≤ (8 + 480 * p) / (s:ℝ)^p := by
  have hu := F.moved_diff t p s l n x i c
  have hv := F.moved_diff t p s l m x i c
  unfold incoming
  rw [← deriv_const_mul _ (hu 0),← deriv_const_mul _ (hv 0)]
  exact norm_difference_of_paths (hu.const_mul _) (hv.const_mul _)
    (fun _ hz => h.initial_shift hw hR hs hx hi hc hz hl hm hn hL)

end Cartesian.Family
end Kpz.Yangian.Corrected

