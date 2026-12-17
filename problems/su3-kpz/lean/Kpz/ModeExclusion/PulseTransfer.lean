import Kpz.ModeExclusion.PulseOperator
import Kpz.ModeExclusion.PulseClip
import Kpz.ModeExclusion.PulsePersistence

/-!
# Persistence of the physical scalar charge in the iterated limit

Orthogonality at the last site and a bounded test of the initial
observable turn uniform trace-norm persistence into Hilbert-norm
persistence. The bound is at every fixed scaled time for physical
exchange in every rank.
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

open Kpz.CurrentBound Microscopic Kpz.Fibre Kpz.LaxFamily Real
variable {n a s : ℕ} {S : Kpz.LaxFamily.Setting n d}
  {T : Hs d →L[ℂ] Hs d} {A : Fin n → Hs d}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
  (ha : a < d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s)

open Kpz.Profile.Optical
variable {M N k : ℕ} {r : ℝ}


open Kpz.Profile.Scatter.Cell

lemma upgrade_finite (hK : 0 < K) (hy : ‖y‖ = ‖x‖)
    (hx : ∀ᶠ j : ℕ in atTop,
      let X := toMat (-(j:ℤ)) (2*j+1) x
      ‖emb (-(j:ℤ)) (2*j+1) (Xᴴ*X)‖ ≤ 3) :
    ‖y-x‖^2 ≤ 4*K*‖observe d (y-x)‖ + 36*(K⁻¹)^2 := by
  have h : ‖⟪x,y-x⟫_ℂ‖ ≤ K*‖observe d (y-x)‖ + K⁻¹*3*‖y-x‖ := by
    apply le_of_tendsto ((tendsto_EL_box x).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=y-x))).norm
    filter_upwards [hx] with j hj
    rw [←emb_toMat]
    exact (test_pair _ _ _ hK).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity)) (norm_nonneg _)) _)
  have e : ‖y-x‖^2 = -2*(⟪x,y-x⟫_ℂ).re := by
    rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex,inner_sub_right,
      Complex.sub_re,hy]
    have hx' := @norm_sq_eq_re_inner ℂ _ _ _ _ x
    rw [RCLike.re_to_complex] at hx'
    linarith
  have h' := (neg_le_abs (⟪x,y-x⟫_ℂ).re).trans ((Complex.abs_re_le_norm _).trans h)
  nlinarith only [h',e,sq_nonneg (‖y-x‖-6*K⁻¹)]

lemma upgrade (hK : 0 < K) (hN : a < 2*N) (hM : 1 ≤ M) (t : ℝ) :
    let X := witness hS ha₁ ha N M
    let Y := U ((N:ℝ)^3*t) X
    ‖Y-X‖^2 ≤ 4*K*‖observe d (Y-X)‖ + 36*(K⁻¹)^2 := by
  intro X Y
  exact upgrade_finite hK ((Regular.dynamics (swapBond d) _).norm_eq X)
    (witness_fourth hS ha ha₁ hN hM)

theorem persistence (hP : S.h = swapM) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun p : ℕ × ℕ =>
      let X := witness hS ha₁ ha p.2 p.1
      ‖U ((p.2:ℝ)^3*t) X-X‖) spatialLimit (𝓝 0) := by
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨B,hB⟩ := uniform_bounds (d:=d) smoothCutoff NeZero.one_le
  have h := trace_persistence hS hP hB ht ha₁ ha
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let K := 12/ε
  have hK : 0 < K := by unfold K;positivity
  have h₁ := (h.const_mul (4*K)).eventually (gt_mem_nhds
    (show 4*K*0 < ε^2/2 by rw [mul_zero];positivity))
  filter_upwards [h₁,ordered_lengths a] with p hp hq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  have h₂ : 36*(K⁻¹)^2 = ε^2/4 := by unfold K; field_simp;ring
  refine (upgrade hS ha ha₁ hK hq.1 hq.2 t).trans_lt ?_
  rw [h₂]
  exact (add_lt_add_left hp _).trans (by nlinarith [sq_pos_of_pos he])

theorem transfer (hP : S.h = swapM) : Transfer hS ha₁ ha := by
  intro t
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · simp only [Microscopic.forward,Nat.cast_zero,mul_zero,Bond.U_zero,sub_self,norm_zero]
    exact tendsto_const_nhds
  exact persistence hS ha ha₁ hP (Nat.cast_pos.mpr ht)

end Kpz.ModeExclusion.Quantum
