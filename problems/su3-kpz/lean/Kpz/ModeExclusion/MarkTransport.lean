import Kpz.ModeExclusion.FluxMotion
import Kpz.ModeExclusion.PhysicalWitness

/-!
# An explicit microscopic bound on escape of a scalar pulse

Subtract the changes of two translates, then compare the first
translate to the average of arbitrarily many disjoint translates.
Their initial values are orthogonal because the last site of each
increment is centred. This removes the integration constant.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

lemma segment_sum (u : ℝ) (m p : ℕ) :
    ∑ i ∈ range p,segment hS R ha₁ ha u (i*m) m = mark hS R ha₁ ha u (p*m) := by
  induction p with
  | zero => simp [mark]
  | succ p ih => rw [sum_range_succ,ih,Nat.succ_mul,mark,mark,sum_range_add];rfl

lemma mark_multiple (u : ℝ) (m p : ℕ) :
    ‖mark hS R ha₁ ha u (p^2*m)‖ = p * ‖mark hS R ha₁ ha u m‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mark_norm,mark_norm]
  push_cast
  ring

/-- A bound independent of the length of the interval. -/
theorem mark_transport (hP : S.h = swapM) (u : ℝ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let w := readScale a s u
    let X := mark hS R ha₁ ha u m
    ‖(swapBond d).U t X - X‖ ≤ ‖w‖ * (2*(2+‖w‖)) * t := by
  intro w X
  let B := ‖w‖ * (2*(2+‖w‖)) * t
  let D (Y : Hs d) := (swapBond d).U t Y - Y
  have he : segment hS R ha₁ ha u 0 m = X := by simp [segment,X,mark]
  have h (p : ℕ) : (p:ℝ)^2 * ‖D X‖ ≤ (p:ℝ)^2 * B + 2 * p * ‖X‖ := by
    let Y := mark hS R ha₁ ha u (p^2*m)
    have hs : ‖(p^2:ℕ) • D X - D Y‖ ≤ (p:ℝ)^2 * B := by
      have hg : (p^2:ℕ) • D X - D Y =
          ∑ i ∈ range (p^2), (D X - D (segment hS R ha₁ ha u (i*m) m)) := by
        simp only [D,sum_sub_distrib,sum_const,card_range,←map_sum,segment_sum,Y,smul_sub]
      rw [hg]
      refine (norm_sum_le _ _).trans ?_
      have h := sum_le_sum (s:=range (p^2)) (f:=fun i =>
          ‖D X - D (segment hS R ha₁ ha u (i*m) m)‖) (g:=fun _ => B) fun i _ => by
        rw [← he]
        exact interval_difference hS R ha₁ ha u hP _ _ ht
      simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow] using h
    have hy : ‖D Y‖ ≤ 2 * p * ‖X‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [Bond.norm_U,show ‖Y‖ = (p:ℝ) * ‖X‖ from mark_multiple hS R ha₁ ha u m p]
      linarith
    have h' := (norm_le_norm_sub_add ((p^2:ℕ) • D X) (D Y)).trans (add_le_add hs hy)
    rwa [← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast,Nat.cast_pow] at h'
  change ‖D X‖ ≤ B
  by_contra! hf
  obtain ⟨p,hp⟩ := exists_nat_gt (2*‖X‖/(‖D X‖-B))
  have hpos := sub_pos.mpr hf
  have h₀ : 0 < (p:ℝ) := lt_of_le_of_lt (by positivity) hp
  have hg := mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos).mp hp) h₀
  linarith only [h p,hg]

theorem witness_transport (hP : S.h = swapM) {N M : ℕ} (hN : a < 2*N) (t : ℕ) :
    ‖forward (witness hS ha₁ ha N M) N t - witness hS ha₁ ha N M‖ ≤
      6 * (N:ℝ)^2 * t / Real.sqrt M := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' : 0 < (N:ℝ) := by positivity
  have hw : ‖readScale a (2*N-a) 0‖ = (N:ℝ)⁻¹ := by
    rw [readScale,width_exact hN.le,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_sq hn'.le]
  rw [forward,witness,map_smul,←smul_sub,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left
    ((mark_transport hS _ ha₁ ha hP _ _ (by positivity)).trans ?_) (by positivity)
  rw [hw]
  calc
    _ ≤ (N:ℝ)⁻¹ * (2*(2+1)) * ((N:ℝ)^3*t) := by
      gcongr
      exact inv_le_one_of_one_le₀ hn
    _ = _ := by field_simp;ring

end Kpz.ModeExclusion.Microscopic
