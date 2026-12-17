import Kpz.ModeExclusion.PulseTriangle

/-!
# Uniform approximation of the scalar charge by two spin factors

A spatial resolution of k ≤ r² N² suffices for an error proportional to r
in trace norm. The bound is uniform in the number M of unit cells.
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


lemma short_lag (hN : a < 2*N) (hM : 1 ≤ M) (hr : 0 ≤ r)
    {b j : ℕ} (hb : b ≤ 2*k) (hj : j ≤ 3*k) (hk : k ≤ r^2*N^2) :
    let R := exteriorRectangle ha.le (2*N-a)
    ‖((√M:ℂ)⁻¹) • delayedMark hS R ha ha₁ (M*N^2) j b - observe d (witness hS ha₁ ha N M)‖ ≤
      4*r*(n*S.V.cT + ‖witness hS ha₁ ha N M‖) := by
  intro R
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc := S.cV_pos
  have hj' : √j ≤ 2*r*N := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,(show (j:ℝ) ≤ 3*k by exact_mod_cast hj).trans (by
      nlinarith only [hk,Nat.cast_nonneg (α:=ℝ) k])⟩
  have hb' : (b:ℝ) ≤ (2*r)^2*((M*N^2:ℕ):ℝ) := by
    push_cast
    rw [←mul_assoc,mul_comm ((2*r)^2),mul_assoc]
    have ht : 1 ≤ (M:ℝ) := by exact_mod_cast hM
    exact (show (b:ℝ) ≤ 2*k by exact_mod_cast hb).trans
      ((show 2*(k:ℝ) ≤ (2*r)^2*N^2 by nlinarith only [hk,Nat.cast_nonneg (α:=ℝ) k]).trans
        (le_mul_of_one_le_left (by positivity) ht))
  let Z := mark hS R ha₁ ha 0 (M*N^2)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((√M:ℂ)⁻¹) • observe d (Sh b Z)) _).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [←smul_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _),norm_sub_rev]
    have h := lag_bound hS R ha ha₁ (by omega) (M*N^2) j b
    rw [width_exact hN.le,Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    calc
      _ ≤ (√M)⁻¹ * (((N:ℝ)^2)⁻¹ * (n * (√M*N*(2*S.V.cT*(2*r*N))))) := by gcongr
      _ = _ := by field_simp;ring
  · change ‖_ - observe d (((√M:ℂ)⁻¹) • Z)‖ ≤ _ * ‖((√M:ℂ)⁻¹) • Z‖
    rw [map_smul,←smul_sub,←map_sub,norm_smul,norm_smul]
    have h := (mark_shift hS R ha₁ ha 0 b (M*N^2)).trans
      (mul_le_mul_of_nonneg_left (mark_small hS R ha₁ ha 0 (by positivity) hb') (by norm_num))
    refine (mul_le_mul_of_nonneg_left ((observe_norm _).trans h) (norm_nonneg _)).trans_eq ?_
    dsimp only [Z]
    ring

def smoothWitness (N M k : ℕ) :=
  ((√M:ℂ)⁻¹) • triangle hS (exteriorRectangle ha.le (2*N-a)) ha ha₁ (M*N^2) k

theorem smooth_close (hN : a < 2*N) (hM : 1 ≤ M) (hr : 0 ≤ r)
    (hk₁ : 1 ≤ k) (hk : k ≤ r^2*N^2) :
    ‖smoothWitness hS ha ha₁ N M k - observe d (witness hS ha₁ ha N M)‖ ≤
      4*r*(n*S.V.cT + ‖witness hS ha₁ ha N M‖) := by
  rw [smoothWitness,triangle_eq]
  simp only [←cutMean_smul]
  refine cutMean_close hk₁ fun c hc => cutMean_close hk₁ fun b hb => cutMean_close hk₁ fun l hl => ?_
  exact short_lag hS ha ha₁ hN hM hr (by omega) (by omega) hk

end Kpz.ModeExclusion.Quantum

