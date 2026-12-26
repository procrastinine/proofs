import Kpz.Ballistic.RectangleDeficit

/-!
# Convergence of the auxiliary spin per unit width

Every component on the center has a limit given by a sum of initial
diagonal entries. Applying the same statement to the projection of
each coordinate vector gives convergence in the full Lie algebra.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalOrder
open Kpz.ThermalDefect.Slots.Rectangular

namespace Colours

variable {d n : ℕ} {S : Kpz.LaxFamily.Setting n d} {p q : Fin n → ℝ}

variable {F : Frame d} [NeZero d]
open Gaps
variable {a : ℕ} {m : ℕ → ℕ} [∀ s, NeZero (m s)]
    (D : ∀ s, RectangleModule (Fin (m s)) d a s) (ha : a ≤ d) (hS : IsDefiningSU S)

abbrev rows := singles (fun s => row (D s) ha hS)

theorem initial_limit (hp : F.Adapted S p) (hq : q ∈ Drude.center (algebra S) p)
    (hm : ∃ k : ℕ, ∀ᶠ s in atTop, m s ≤ (s+1)^k) :
    Tendsto (fun s => q ⬝ᵥ perWidth (rows D ha hS) p s) atTop
      (𝓝 (initial a (entries (F.read S q)))) := by
  obtain ⟨C,hC,hs⟩ := splits (defining_positive (S:=S)).ne' hq
  have ht := (sublinear hm).const_mul C
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with s h
  have hne : (s:ℝ) ≠ 0 := by positivity
  rw [Real.norm_eq_abs,perWidth,dotProduct_smul,smul_eq_mul,polarization_dot,
    ← mul_div_assoc,inv_mul_eq_div,div_sub' hne,abs_div,abs_of_pos (by positivity : (0:ℝ) < s)]
  exact div_le_div_of_nonneg_right (row_bound (D s) ha hS hp hq hC hs) (by positivity)

theorem rectangle_limit (hp : F.Adapted S p) (hm : ∃ k : ℕ, ∀ᶠ s in atTop, m s ≤ (s+1)^k) :
    ∃ w ∈ Drude.center (algebra S) p, Tendsto (perWidth (rows D ha hS) p) atTop (𝓝 w) ∧
      ∀ q ∈ Drude.center (algebra S) p, q ⬝ᵥ w = initial a (entries (F.read S q)) := by
  let Z := Drude.center (algebra S) p
  have hz (s) : perWidth (rows D ha hS) p s ∈ Z :=
    Z.smul_mem _ (polarization_center _ _)
  choose v hv he using component Z
  let w : Fin n → ℝ := fun b => initial a (entries (F.read S (v b)))
  have hw : Tendsto (perWidth (rows D ha hS) p) atTop (𝓝 w) := by
    rw [tendsto_pi_nhds]
    exact fun b => (initial_limit D ha hS hp (hv b) hm).congr
      (fun s => he b _ (hz s))
  refine ⟨w,Z.isClosed_of_finiteDimensional.mem_of_tendsto hw (.of_forall hz),hw,fun q hq => ?_⟩
  have ht : Tendsto (fun s => q ⬝ᵥ perWidth (rows D ha hS) p s) atTop (𝓝 (q ⬝ᵥ w)) :=
    tendsto_finsetSum _ fun b _ => (tendsto_pi_nhds.mp hw b).const_mul _
  exact tendsto_nhds_unique ht (initial_limit D ha hS hp hq hm)

end Colours

end Kpz.Ballistic
