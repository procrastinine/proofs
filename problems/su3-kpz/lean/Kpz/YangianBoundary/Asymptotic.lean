import Kpz.YangianBoundary.Cost

/-!
# Second-order coefficients at large rapidity

Three coefficients are recorded using a single scaled remainder.
The product formula respects the order of the factors. In particular
it applies directly to the ordered monodromy matrix.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Expansion (f : ℝ → E) (a b c : E) : Prop :=
  Tendsto (fun u : ℝ => u^2 • (f u - a) - u • b) atTop (𝓝 c)

namespace Expansion

variable {f g : ℝ → E} {a b c x y z : E}

lemma const (a : E) : Expansion (fun _ => a) a 0 0 := by
  simp [Expansion]

lemma pure {c : E} (h : Tendsto (fun u : ℝ => u^2 • f u) atTop (𝓝 c)) :
    Expansion f 0 0 c := by simpa [Expansion] using h

lemma eq (h : Expansion f a b c) (e : ∀ u, f u = g u) : Expansion g a b c :=
  funext e ▸ h

lemma first (h : Expansion f a b c) :
    Tendsto (fun u => u • (f u - a)) atTop (𝓝 b) := by
  have h' := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (show Tendsto _ _ _ from h)).add_const b
  rw [zero_smul,zero_add] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [smul_sub,smul_smul,smul_smul,inv_mul_cancel₀ hu.ne',one_smul,sub_add_cancel]
  rw [show u⁻¹*u^2 = u by field_simp]

lemma limit (h : Expansion f a b c) : Tendsto f atTop (𝓝 a) := by
  have h' := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul h.first).add_const a
  rw [zero_smul,zero_add] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [smul_smul,inv_mul_cancel₀ hu.ne',one_smul,sub_add_cancel]

lemma unique (h : Expansion f a b c) (k : Expansion f a b z) : c = z :=
  tendsto_nhds_unique h k

lemma add (h : Expansion f a b c) (k : Expansion g x y z) :
    Expansion (fun u => f u + g u) (a+x) (b+y) (c+z) := by
  unfold Expansion at *
  exact (h.add k).congr' (Eventually.of_forall fun _ => by module)

lemma sub (h : Expansion f a b c) (k : Expansion g x y z) :
    Expansion (fun u => f u - g u) (a-x) (b-y) (c-z) := by
  unfold Expansion at *
  exact (h.sub k).congr' (Eventually.of_forall fun _ => by module)

lemma map (h : Expansion f a b c) (L : E →L[ℝ] F) :
    Expansion (fun u => L (f u)) (L a) (L b) (L c) := by
  unfold Expansion at *
  exact ((L.continuous.tendsto c).comp h).congr'
    (Eventually.of_forall fun _ => by simp [map_sub])

lemma sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {a b c : ι → E}
    (h : ∀ i ∈ s, Expansion (f i) (a i) (b i) (c i)) :
    Expansion (fun u => ∑ i ∈ s, f i u) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  unfold Expansion at *
  simp only [← Finset.sum_sub_distrib, Finset.smul_sum]
  exact tendsto_finsetSum _ h

end Expansion

end

namespace Expansion

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f g : ℝ → A} {a b c x y z : A}

lemma mul (h : Expansion f a b c) (k : Expansion g x y z) :
    Expansion (fun u => f u * g u) (a*x) (b*x + a*y) (c*x + a*z + b*y) := by
  have hp := h.first.mul k.first
  unfold Expansion at *
  apply (((h.mul_const x).add (k.const_mul a)).add hp).congr'
  filter_upwards with u
  simp only [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub]
  module

lemma adjoint [StarRing A] [ContinuousStar A] [StarModule ℝ A] (h : Expansion f a b c) :
    Expansion (fun u => star (f u)) (star a) (star b) (star c) := by
  unfold Expansion at *
  exact h.star.congr' (Eventually.of_forall fun _ => by simp)

end Expansion

end Kpz.Yangian.BoundaryRow
