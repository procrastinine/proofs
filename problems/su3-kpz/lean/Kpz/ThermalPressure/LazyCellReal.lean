import Kpz.ThermalPressure.LazyGate
import Kpz.Profile.WaveRectangleRows
import Kpz.Profile.ScatterFusionSimilarity
import Kpz.Profile.WaveDrift

/-!
# An explicit gap for every equivariant image of a two-eigenvalue charge
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.RectangleModule
open Kpz.Yangian.Cells Kpz.Profile.Casimir Finset

variable {S : Kpz.LaxFamily.Setting n d} {a s m : ℕ} {q : One d}


variable {A : Rep S.𝔤 α} {κ c W u : ℝ}

omit [Nonempty α] [NeZero d] in
lemma lax_image (hR : R.R = Rof A κ c W u)
    (hZ : Zof A κ c * Zof A κ c = (W:ℂ) • 1) (hW : 0 < u^2+W)
    (F : Module.End ℂ (Matrix α α ℂ))
    (hF : ∀ i X, F (adM (A.T i) X) = adM (A.T i) (F X))
    {X : Matrix α α ℂ} (hX : X ∈ Submodule.span ℂ (Set.range A.T)) :
    Quadratic.singleton R (F X) =
      ((1 - κ^2*S.V.cT*S.𝔤.Cadj/2/(u^2+W) : ℝ):ℂ) • F X := by
  have hY : A.cas X = (S.𝔤.Cadj:ℂ) • X :=
    eigenspace_span (F:=A.casL) A.cas_T hX
  have he : A.cas (F X) = F (A.cas X) := by
    simp only [casimir_eq,map_sum,hF]
  rw [singleton_formula,hR,auxHom_apply,conj_Rof A κ c W u hW,trR_smul,
    trR_sandwich A κ c W u hZ,he,hY,map_smul,smul_smul,← sub_smul,smul_smul]
  congr 1
  have hn : ((u:ℂ)^2+W) ≠ 0 := by exact_mod_cast hW.ne'
  push_cast
  field_simp

theorem lax_gap (m : ℕ) [NeZero m] (hR : R.R = Rof A κ c W u)
    (hZ : Zof A κ c * Zof A κ c = (W:ℂ) • 1) (hW : 0 < u^2+W)
    {z U : ℝ} (he : z = 1 - κ^2*S.V.cT*S.𝔤.Cadj/2/(u^2+W))
    (hu : 0 ≤ U) (hz : 1 ≤ 2*U^2*(1-|z|)) :
    AdjointGap (cellGate R m) A.T U := by
  intro F hF X hX
  have hs : |z| ≤ 1 := by
    by_contra! h₀
    linarith only [hz,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg U) (sub_nonpos.mpr h₀.le)]
  have hpow : z^m ≤ |z| := by
    apply (le_abs_self _).trans
    rw [abs_pow]
    exact pow_le_of_le_one (abs_nonneg _) hs (NeZero.ne _)
  have hc : Quadratic.singleton (cellGate R m) (F X) = ((z^m:ℝ):ℂ) • F X := by
    have h := lax_image hR hZ hW F hF hX
    rw [← he] at h
    rw [singleton_power,Complex.ofReal_pow]
    clear hpow ‹NeZero m›
    induction m with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul,pow_succ]
  apply le_of_sq_le_sq _ (mul_nonneg hu (normalizedHS_nonneg _))
  rw [mul_pow,energy_singleton hc]
  have hw := hz.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hpow 1) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (normalizedHS (F X)))]

/-- The fundamental-site real gate has a nonnegative spin multiplier.
The formula persists on all adjoint copies, independently of multiplicity. -/
theorem real_cell_gap (P : RectangleModule α d a s) (hS : IsDefiningSU S)
    (ha₀ : 1 ≤ a) (ha : a ≤ d) (hs : 1 ≤ s) (u : ℝ) (m : ℕ) [NeZero m] :
    AdjointGap (cellGate (P.realGate S hS ha ha₀ u) m) (P.aux S hS ha).T
      (halfWidth a s + |u|) := by
  have hw := width_ge_one ha₀ hs
  have hr := positive_denom ha₀ u s
  apply lax_gap (z:=1 - 1/(u^2+halfWidth a s ^2)) m (P.realGate_R S hS ha ha₀ u)
    (P.zof_square S hS ha) hr
  · rw [hS.cV ⟨0,dimension_pos hS⟩,hS.Cadj (dimension_pos hS)]
    have hd := dimension_real S
    field_simp
  · linarith [abs_nonneg u]
  have hw' : 1 ≤ u^2 + halfWidth a s ^ 2 := by nlinarith [sq_nonneg u]
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hr).mpr hw')),sub_sub_cancel,
    ← mul_div_assoc,mul_one,le_div_iff₀ hr]
  nlinarith [sq_abs u,abs_nonneg u]


end HalfLine

end Kpz.ThermalPressure
