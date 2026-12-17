import Kpz.YangianBoundary.Homogeneous

/-!
# The same local perturbation in every large volume

Number the unused register first, followed by the probe and the
ordinary sites. Enlarging the interval simply tensors both the
perturbation and its leading coefficient with identities.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L M : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

omit [NeZero d] in
lemma embed_perturbation (f : Fin L ↪ Fin M) (F : ChainOp d L →⋆ₐ[ℂ] ChainOp d M)
    (hf : ∀ i A, F (loc i A) = loc (f i) A) {p i : Fin L} (h : p ≠ i)
    (l : Word p) (x : Flows) (u : ℝ) :
    F (perturbation Q h l x u) =
      perturbation Q (f.injective.ne h) (l.map (rename f)) x u := by
  have e : F (turn Q h u) = turn Q (f.injective.ne h) u :=
    rename_pair f F hf h _
  have e' : F (turn Q h u)ᴴ = (turn Q (f.injective.ne h) u)ᴴ :=
    (map_star F (turn Q h u)).trans (congrArg Matrix.conjTranspose e)
  rw [perturbation,perturbation,map_sub,map_mul,map_mul,e,e',← rename_interaction Q f F hf,
    ← rename_interaction Q f F hf]
  rfl

def defect (L : ℕ) [NeZero L] (x : Flows) :=
  perturbation Q (raised_ne L) (raised L) x

def leading (L : ℕ) [NeZero L] (x : Flows) :=
  endpoint Q (raised L) x (pair (raised_ne L) (shiftedPair Q))

variable [NeZero L] [NeZero M] {x : Flows}

lemma defect_limit (L : ℕ) [NeZero L] (x : Flows) :
    Tendsto (fun u : ℝ => u^2 • defect Q L x u) atTop (𝓝 (leading Q L x)) :=
  perturbation_limit Q (raised_ne L) (raised L) x

lemma defect_shift (h : L ≤ M) (hx : width x < L) (u : ℝ) :
    defect Q M x u = padL d 0 (M+1) 0 (L+1) (defect Q L x u) := by
  have he : 0+(L+1) ≤ M+1 := by omega
  have hd := raised_sites M
  have hi := raised_fresh M
  rw [raised_cut h] at hd hi
  have hw : width x ≤ ordinary (initialRaised h) := by
    unfold initialRaised raised
    erw [renamed_count,renamed_count,plain_count]
    omega
  rw [defect,raised_cut h,perturbation_local Q (raised_ne M) hd hi hw]
  exact (embed_perturbation Q (Fin.castLEEmb (Nat.succ_le_succ h)) (padStar he 0)
    (fun i A => padL_loc he 0 i _ (by simp) A) (raised_ne L) (raised L) x u).symm

lemma leading_shift (h : L ≤ M) (hx : width x < L) :
    leading Q M x = padL d 0 (M+1) 0 (L+1) (leading Q L x) := by
  have hh := ((padL d 0 (M+1) 0 (L+1)).continuous_of_finiteDimensional.tendsto
    (leading Q L x)).comp (defect_limit Q L x)
  refine tendsto_nhds_unique (defect_limit Q M x) (hh.congr' ?_)
  filter_upwards with u
  rw [Function.comp_apply,← Complex.coe_smul,map_smul,Complex.coe_smul,defect_shift Q h hx]

def localError (x : Flows) (u : ℝ) :=
  let L := width x+1
  ‖u^2 • defect Q L x u - leading Q L x‖ + 2 * u^2 * ‖defect Q L x u‖^2

lemma localError_zero (x : Flows) : Tendsto (localError Q x) atTop (𝓝 0) := by
  let L := width x+1
  have h := defect_limit Q L x
  have h₁ := (h.sub_const (leading Q L x)).norm
  have h₂ := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).mul (h.norm.pow 2)
  have h' := h₁.add (h₂.const_mul 2)
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_mul,mul_zero,add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  change _ = ‖u^2 • defect Q L x u - leading Q L x‖ + 2*u^2*‖defect Q L x u‖^2
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg u)]
  field_simp

lemma localError_bound (h : width x < L) (u : ℝ) :
    ‖u^2 • defect Q L x u - leading Q L x‖ + 2*u^2*‖defect Q L x u‖^2 ≤
      localError Q x u := by
  have h' : width x + 1 ≤ L := h
  have hp : 0+(width x+1+1) ≤ L+1 := by omega
  rw [defect_shift Q h' (by omega),leading_shift Q h' (by omega),
    ← Complex.coe_smul,← map_smul,← map_sub,Complex.coe_smul]
  exact add_le_add (norm_padL_le hp ..)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_padL_le hp ..) _)
      (by positivity))

end Kpz.Yangian.BoundaryRow
