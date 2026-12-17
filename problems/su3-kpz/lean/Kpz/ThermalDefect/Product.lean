import Kpz.ThermalDefect.Sweep

/-!
# Multiplicativity of the thermodynamic ratio
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

variable [Nonempty ι] [Nonempty κ] {η : Bond d} {R T : Term κ d}

theorem Passage.product (h : Passage η R Y T) (X : Term ι d) :
    limit η 1 (incoming X R Y) = limit η 1 X * limit η 1 Y := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η (1/2))
  let K := ‖η.h‖
  let D := max ‖X‖ ‖T‖
  let g := fun l : ℕ => 4*l+2
  have hg : Tendsto g atTop atTop :=
    tendsto_atTop_mono (f:=id) (by intro l; unfold g; simp; omega) tendsto_id
  have ht : Tendsto (fun l : ℕ => loss L K 1 D * L.q⁻¹^l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr L.qpos).le
      (inv_lt_one_of_one_lt₀ L.rate)).const_mul (loss L K 1 D)
  have hf := (((single_limit η 1 (incoming X R Y)).sub
    ((single_limit η 1 X).mul (single_limit η 1 Y))).norm).comp hg
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto hf ht ?_
  filter_upwards [hg.eventually (h.separate X),hg.eventually h.at_end] with l h₁ h₂
  change ‖single η 1 (incoming X R Y) (g l) -
    single η 1 X (g l) * single η 1 Y (g l)‖ ≤ _
  rw [h₁,← h₂]
  exact separation L le_rfl le_rfl (term_on 0 X) (term_on (Fin.last (g l)) T)
    ((term_norm _ _).trans (le_max_left _ _)) ((term_norm _ _).trans (le_max_right _ _))
    le_rfl

theorem Passage.centred_product (h : Passage η R Y T) (X : Term ι d) :
    limit η 1 (centred (incoming X R Y)) =
      limit η 1 (centred X) * limit η 1 (centred Y) := by
  rw [limit_centred,limit_centred,limit_centred,h.product,incoming_mean h.invertible,
    Complex.exp_add]
  ring

omit [NeZero d] [Nonempty ι] in
lemma centred_herm (h : Xᴴ = X) : (centred X)ᴴ = centred X := by
  have he : star (ntr X) = ntr X := by
    rw [ntr,star_mul,star_inv₀,star_natCast,← trace_conjTranspose,h,mul_comm]
  rw [centred,conjTranspose_sub,h,conjTranspose_smul,he,conjTranspose_one]

lemma centred_limit_pos (η : Bond d) (h : Xᴴ = X) :
    0 < (limit η 1 (centred X)).re ∧ (limit η 1 (centred X)).im = 0 :=
  limit_pos η 1 (centred_herm h)

lemma BasisChange.nonzero (h : BasisChange X Y) (η : Bond d) (hy : Yᴴ = Y) :
    limit η 1 (centred X) ≠ 0 := by
  rw [limit_centred,h.limit_eq]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  intro he
  simpa [he] using (limit_pos η 1 hy).1

theorem Passage.no_zero [Nonempty μ] (h : Passage η R Y T) (he : BasisChange (incoming X R Y) Z)
    (hz : Zᴴ = Z) :
    limit η 1 (centred X) ≠ 0 ∧ limit η 1 (centred Y) ≠ 0 := by
  have ha := he.nonzero η hz
  rw [h.centred_product] at ha
  exact mul_ne_zero_iff.mp ha

end Kpz.ThermalDefect
