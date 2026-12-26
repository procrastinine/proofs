import Kpz.Fluctuation.VectorIntegral
import Kpz.Fluctuation.Symmetries

/-!
# Averages of the initial field over left intervals

The increment ending at zero is the limit of a block containing
the origin. Its norm grows at most as the square root of the length,
so incomplete unit intervals do not affect the averaged current.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open MeasureTheory

variable (ht : trace q = 0)

def leftIncrement (x : ℝ) : Space d :=
  (block_strong ht (le_max_right x 0)).vec

lemma leftIncrement_eq {x : ℝ} (hx : 0 ≤ x) :
    leftIncrement ht x = (block_strong ht hx).vec := by
  unfold leftIncrement
  exact Strong.vec_congr _ _ fun _ => by rw [max_eq_left hx]

lemma leftIncrement_bound (hh : qᴴ = q) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    ‖leftIncrement ht x‖ ≤ Real.sqrt (y * chi q) := by
  rw [leftIncrement_eq ht hx]
  exact le_of_tendsto (block_strong ht hx).vec_norm (.of_forall (block_bound hh ht hx hy))

theorem leftIncrement_continuous : Continuous (leftIncrement ht) := by
  refine strong_continuous (fun N x => block q N (max x 0)) ?_
  intro x s hs
  let M := fun N => cells (max (s N) 0) N
  have h : Tendsto (scale M) atTop (𝓝 (max x 0)) :=
    floor_scaled (hs.max tendsto_const_nhds)
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
      (.of_forall fun _ => le_max_right _ _)
  have hm : Sized M := ⟨_,h⟩
  refine ⟨strong_field (located_left hm) hm ht,Strong.vec_interlace _ _ ?_⟩
  let K := fun N => if Even N then M N else cells (max x 0) N
  have hk : Sized K := ⟨_,(interlace_limit h (cells_limit (le_max_right x 0))).congr
    fun N => by dsimp only [scale,K]; split <;> rfl⟩
  refine (strong_field (located_left hk) hk ht).congr (.of_forall fun N => ?_)
  dsimp only [field,leftStart,K,block]
  split <;> rfl

lemma leftIncrement_integrable (R : ℝ) :
    IntegrableOn (leftIncrement ht) (Set.Ioc 0 R) :=
  ((leftIncrement_continuous ht).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Set.Ioc_subset_Icc_self

def fieldRamp (R : ℝ) : Space d :=
  R⁻¹ • ∫ x in Set.Ioc 0 R, leftIncrement ht x

lemma Strong.vec_real_smul (hx : Strong X) (c : ℝ) :
    (hx.real_smul c).vec = c • hx.vec := by
  rw [← Complex.coe_smul,← hx.vec_smul]
  exact Strong.vec_congr _ _ fun N => (Complex.coe_smul _ _).symm

lemma fieldRamp_nat (hh : qᴴ = q) (R : ℕ) :
    fieldRamp ht R = (ramp_strong hh ht R).vec := by
  unfold fieldRamp
  change _ = ((block_dominated hh ht R).strong.real_smul (R:ℝ)⁻¹).vec
  rw [Strong.vec_real_smul]
  congr 1
  symm
  refine (block_dominated hh ht R).vec_integral (leftIncrement_integrable ht R) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact ⟨block_strong ht hx.1.le,(leftIncrement_eq ht hx.1.le).symm⟩


lemma fieldRamp_remainder (hh : qᴴ = q) {R : ℝ} (hR : 1 ≤ R) :
    ‖fieldRamp ht R - ((⌊R⌋₊:ℝ)/R) • fieldRamp ht ⌊R⌋₊‖ ≤ Real.sqrt (chi q / R) := by
  let m := (⌊R⌋₊:ℝ)
  have hm : 0 < m := by
    have : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
    unfold m; positivity
  have hr : 0 < R := by linarith
  have hmr : m ≤ R := Nat.floor_le hr.le
  have he : (∫ x in Set.Ioc 0 R, leftIncrement ht x) =
      (∫ x in Set.Ioc 0 m, leftIncrement ht x) + ∫ x in Set.Ioc m R, leftIncrement ht x := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hm.le hmr]
    exact setIntegral_union (Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy.1)) measurableSet_Ioc
      (leftIncrement_integrable ht m) ((leftIncrement_integrable ht R).mono_set
        (Set.Ioc_subset_Ioc hm.le le_rfl))
  change ‖fieldRamp ht R - (m/R) • fieldRamp ht m‖ ≤ _
  have hb : ‖∫ x in Set.Ioc m R, leftIncrement ht x‖ ≤ Real.sqrt (R * chi q) := by
    refine (norm_setIntegral_le_of_norm_le_const (by simp : volume (Set.Ioc m R) < ⊤)
      (fun x hx => leftIncrement_bound ht hh (hm.le.trans hx.1.le) hx.2)).trans ?_
    refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
    rw [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hmr)]
    linarith [show R < m+1 from Nat.lt_floor_add_one R]
  rw [fieldRamp,fieldRamp,he,smul_add,smul_smul,show m/R*m⁻¹=R⁻¹ by field_simp,
    add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ R⁻¹)).trans ?_
  rw [← Real.sqrt_sq (show 0 ≤ R⁻¹ by positivity),← Real.sqrt_mul (sq_nonneg _),
    show (R⁻¹)^2 * (R*chi q) = chi q / R by field_simp]



theorem flux_integral (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (t : ℝ) :
    Tendsto (fun R : ℝ => fieldRamp ht R - flow hd t (fieldRamp ht R))
      atTop (𝓝 (flux hd hh ht t)) := by
  let g := fun R : ℝ => fieldRamp ht R - ((⌊R⌋₊:ℝ)/R) • fieldRamp ht ⌊R⌋₊
  have hs : Tendsto g atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun R hR => fieldRamp_remainder ht hh hR) ?_
    simpa using (tendsto_const_nhds.div_atTop (a:=chi q) (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop)).sqrt
  have ha := tendsto_nat_floor_div_atTop.smul
    ((flux_ramp hd hh hq ht t).comp (tendsto_nat_floor_atTop (α:=ℝ)))
  have hb := ha.add (hs.sub (((flow hd t).continuous.tendsto 0).comp hs))
  rw [one_smul,map_zero,sub_zero,add_zero] at hb
  refine hb.congr fun R => ?_
  simp only [Function.comp_apply, g, fieldRamp_nat ht hh, map_sub,
    ← Complex.coe_smul,map_smul, smul_sub,flow_apply]
  abel


end Kpz.Fluctuation
