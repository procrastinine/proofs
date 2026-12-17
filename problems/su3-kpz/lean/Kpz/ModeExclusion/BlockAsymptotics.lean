import Kpz.ModeExclusion.BlockPower

/-!
# Trace moments at the microscopic scaling limit
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.ThermalState
variable {n k : ℕ}

variable {N i j t M : ℕ}
open Kpz.ModeExclusion.Microscopic.Interval

lemma inverse_length :
    Tendsto (fun N : ℕ => ((N:ℂ)⁻¹)^2) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  simpa using (h.ofReal.pow 2)

lemma unit_second (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (hN : 0 < N) :
    blockMoment q N 2 = 1 := by
  have h : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [blockMoment,degree_two hh ht hn,Nat.cast_pow,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ h)]

lemma block_fourth (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) :
    Tendsto (fun N => blockMoment q N 4) atTop (𝓝 3) := by
  have h := (inverse_length.mul_const (ntr (q^4)-3)).const_add 3
  rw [zero_mul,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have h : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [blockMoment,degree_four hh ht hn,Nat.cast_pow]
  field_simp
  ring

lemma block_sixth (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) :
    Tendsto (fun N => blockMoment q N 6) atTop (𝓝 15) := by
  let c : ℂ := 15*ntr (q^4)+10*ntr (q^3)^2
  have h := ((inverse_length.mul_const (c-45)).add
    ((inverse_length.pow 2).mul_const (ntr (q^6)-c+30))).const_add 15
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have h : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [blockMoment,degree_six hh ht hn,Nat.cast_pow]
  dsimp [c]
  field_simp
  ring

end Kpz.ModeExclusion.Microscopic
