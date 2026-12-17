import Kpz.ModeExclusion.GaugeArcSignal
import Kpz.Profile.ScatterGaugeTrial

/-!
# The two independent estimates on finite words

The unshifted observations and their relative rotation are evaluated
with the same rearrangement at the origin. The former needs an accurate
comparison at two times and the latter a bound on a finite grid.
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Kpz.LaxFamily Set Filter Topology
open scoped ComplexConjugate ProbabilityTheory Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (κ i)]
  {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [Fintype γ]
  {l : ι → RowLabel} {L M : List ι} {N R K U s x ε : ℝ}
  {V T : (ι → Plane (Fin d)) → ι → Plane (Fin d)}
  {A : Observation α l R K L} {B : Observation β l R K M} {C : Cuts γ L M}

namespace Tests
variable (W : Tests d A B C)
  (J : ∀ i, JointRows hS (S.V.T i) (probe S i) (κ i)) (a : ι → Fin (d-1))

def cost (C : Cuts γ L M) (l : ι → RowLabel) (f g : γ → ℝ) (s N : ℝ) (i : Fin n) :=
  polarized f g (C.factorTable a (fun i => moved (l i) s) N (J i))

omit [DecidableEq ι] in
lemma expense_limit (u v : γ → ℝ) (i : Fin n) (U : ℝ) :
    Tendsto (fun N => C.expense u v (probe S i) U N) atTop (𝓝 0) := by
  unfold Cuts.expense View.tolerance
  rw [show -(1:ℝ) / 6 = -(1/6) by ring]
  simpa only [mul_zero,zero_div] using
    (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).const_mul
      (2 * costConstant (probe S i) * (1 + (Fintype.card ι:ℝ))^14 * U^15)).const_mul
        ((∑ i, |u i|)*(∑ j, |v j|))).div_const 2

lemma arc_value (ht : Reorders l L M T) (hg : Geometry (fun i => moved (l i) s) U N)
    (hc : ∀ k, |cost J a C l W.f W.g s N k - x| +
      C.expense W.f W.g (probe S k) U N ≤ ε) :
    |correlation A B (planeLaws d (Cell.height ∘ a)) T (averageTrace S)
      A.cosine B.cosine s - x| ≤ ε := by
  have hs := hg.separated A.cut.nodup
  obtain ⟨V,hV,hc',_⟩ := permute_exists _ (planeLaws_invariant d (Cell.height ∘ a)) ht.perm hs
  rw [Cuts.correlation_observed C A B ht hV hc' hs _ W.left W.right]
  exact View.correlation_estimate (C.entry hV) (C.entry hV) J a hg A.cut.nodup
    W.left.centered W.right.centered hc

lemma arc_rotation (ht : Reorders l L M T) (hg : Geometry (fun i => moved (l i) s) U N)
    (hc : ∀ k, cost J a C l W.r W.r s N k +
      C.expense W.r W.r (probe S k) U N ≤ x) :
    rotationError A B (planeLaws d (Cell.height ∘ a)) T s ≤ 2*S.V.cT*(n*x) := by
  have hs := hg.separated A.cut.nodup
  obtain ⟨V,hV,hc',_⟩ := permute_exists _ (planeLaws_invariant d (Cell.height ∘ a)) ht.perm hs
  rw [Cuts.rotation_observed C A B ht hV hc' hs _ W.rotate]
  exact View.rotation_estimate (C.entry hV) J a hg A.cut.nodup W.rotate.centered hc

end Tests
end Kpz.Profile.Gauge
