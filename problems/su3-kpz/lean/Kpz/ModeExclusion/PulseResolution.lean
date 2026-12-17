import Kpz.ModeExclusion.PulseMesh
import Kpz.ModeExclusion.PulsePinning

/-!
# Weight transfer without quadrature

The fine mesh is sampled at stride j. At the reference scale N₀
the same displacements become consecutive sites. Both averages
therefore admit exactly the same trigonometric expansion.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}

open Finset
variable {m j : ℕ} {N₀ b : ℝ} {X Y : ℝ → ℝ}

def meshOffset (N₀ : ℝ) (i l : ℕ) := ((i:ℝ)-l)/N₀^2

lemma mesh_frequency (h₀ : 0 < N₀) (he : N^2 = j*N₀^2)
    (i l : ℕ) (k : ℝ) :
    cos (((l:ℝ)-i)*j*k) = shiftCos N (meshOffset N₀ i l) k := by
  unfold shiftCos meshOffset
  rw [he]
  congr 1
  field_simp
  ring

omit [IsMarkovKernel κ] in
lemma mesh_expansion (hi : Integrable (deviation f) (brillouin ⊗ₘ κ))
    (h₀ : 0 < N₀) (he : N^2 = j*N₀^2) (m : ℕ) :
    weightedCost κ N (meshWeight m j) f =
      (∑ i ∈ range m, ∑ l ∈ range m,
        weightedCost κ N (shiftCos N (meshOffset N₀ i l)) f)/(m:ℝ)^2 := by
  have hz (i l : ℕ) := shifted_integrable (N:=N) hi (meshOffset N₀ i l)
  unfold weightedCost
  simp_rw [mesh_cos,mesh_frequency h₀ he,div_mul_eq_mul_div,Finset.sum_mul]
  rw [integral_div,integral_finsetSum (range m)
    (fun i _ => integrable_finsetSum (range m) (fun l _ => hz i l))]
  simp_rw [integral_finsetSum (range m) (fun l _ => hz _ l),←Finset.sum_div]
  rw [div_right_comm]

omit [IsMarkovKernel κ] in
lemma AngularComparison.integrable (h : AngularComparison J N f X Y a b) :
    Integrable (deviation f) (brillouin ⊗ₘ κ) := by
  have he : J.dynamics N 0 0 = 1 := by
    funext p
    simp [JointRows.dynamics]
  have hi := (h.mixed 0 (by norm_num)).1
  rwa [he,one_mul] at hi

lemma meshOffset_le (h₀ : 0 < N₀) (hm : m ≤ N₀^2)
    {i l : ℕ} (hi : i ∈ range m) (hl : l ∈ range m) :
    |meshOffset N₀ i l| ≤ 1 := by
  have h₁ : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
  have h₂ : (l:ℝ) < m := by exact_mod_cast mem_range.mp hl
  rw [meshOffset,abs_div,abs_of_nonneg (sq_nonneg N₀),div_le_one (by positivity),abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) l]

theorem AngularComparison.mesh (h : AngularComparison J N f X Y a b)
    (h₀ : AngularComparison J N₀ g X Y a b)
    (hm : m ≤ N₀^2) (hm' : 1 ≤ m) (he : N^2 = j*N₀^2) :
    (1-a)*weightedCost κ N (meshWeight m j) f ≤
      (1+a)*weightedCost κ N₀ (meshWeight m 1) g + (48*a+4*b) := by
  rw [mesh_expansion h.integrable h₀.scale he,
    mesh_expansion h₀.integrable h₀.scale (by simp : N₀^2 = (1:ℕ)*N₀^2)]
  rw [←mul_div_assoc,←mul_div_assoc,div_add' _ _ _ (by positivity),div_le_div_iff_of_pos_right (by positivity)]
  have hc : (48*a+4*b)*(m:ℝ)^2 = ∑ _i ∈ range m, ∑ _l ∈ range m, (48*a+4*b) := by
    simp only [sum_const,card_range,nsmul_eq_mul]; ring
  rw [hc]
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  exact sum_le_sum (fun i hi => sum_le_sum (fun l hl =>
    h.transfer h₀ (meshOffset_le h₀.scale hm hi hl)))

variable [NeZero (d-1)]

theorem Reference.mesh (h : Reference J hb H δ A u N)
    (h₀ : Reference J hb H δ A u N₀)
    (hv : 4 < v) (hv' : v ≤ u) (ha : 0 < a)
    (hL : 2+|y|+|t| ≤ L) (hm : m ≤ N₀^2) (hm' : 1 ≤ m) (he : N^2 = j*N₀^2) :
    let he' := inv_pos.mpr (by linarith : 0 < v)
    (1-a)*weightedCost κ N (meshWeight m j) (translatedList J hb he' N y t) ≤
      (1+a)*weightedCost κ N₀ (meshWeight m 1) (translatedList J hb he' N₀ y t) +
      (48*a+4*pinningError A H L u a) :=
  (h.angular hv hv' ha hL).mesh (h₀.angular hv hv' ha hL) hm hm' he

end Kpz.ModeExclusion
