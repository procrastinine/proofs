import Kpz.Profile.WaveOriginGate
import Kpz.Profile.WaveOriginSlope
import Kpz.Profile.WaveLag

/-!
# The translation and the Hamiltonian at the fundamental row

At the origin in rapidity the row translates the charge by a single
site. Its derivative is the same translation applied to the derivative
of the physical time evolution.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace Origin

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (R : RectangleModule ι d 1 1)

theorem cut_derivative (hS : IsDefiningSU S) (hP : S.h = swapM)
    (ha : 1 ≤ d) (hh : q.IsHermitian) (ht : trace q = 0) :
    let b (u : ℝ) := (R.realGate S hS ha le_rfl u).bn (R.action q) 0
    b 0 = qv q 0 ∧ HasDerivAt b (jv q (-1)) 0 := by
  intro b
  have hx : ‖qv q 0‖^2 = chi q := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),inner_qv_qv_self hh]
    rfl
  have hj : ‖jv q (-1)‖^2 = 2*chi q := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),inner_jv_jv_self hh ht]
    rfl
  have hc : 0 ≤ chi q := by rw [← hx]; positivity
  have ho := inner_qv_jv ht 0 (-1)
  refine hasDerivAt_of_quadratic hc ?_
  intro u
  have h : ‖b u‖^2 ≤ chi q ∧
      ⟪qv q 0,b u⟫_ℂ = ((chi q * (1/(u^2+1)):ℝ):ℂ) ∧
      ⟪jv q (-1),b u⟫_ℂ = ((chi q * (2*u/(u^2+1)^2):ℝ):ℂ) := by
    obtain ⟨y,rfl⟩ := exists_site_charge hS hh ht
    exact charge_overlaps R hS hP ha y u
  exact quadratic_error hx hj ho h.1 h.2.1 h.2.2

theorem gate_derivative (hS : IsDefiningSU S) (hP : S.h = swapM)
    (ha : 1 ≤ d) (hh : q.IsHermitian) (ht : trace q = 0) :
    let v (u : ℝ) := (R.realGate S hS ha le_rfl u).Trow (qv q 0)
    v 0 = Sh (-1) (qv q 0) ∧
    HasDerivAt v (Sh (-1) (jv q (-1) - jv q 0)) 0 := by
  intro v
  let b (u : ℝ) := (R.realGate S hS ha le_rfl u).bn (R.action q) 0
  have he : v = fun u => qv q 0 + Sh (-1) (b u) - b u := by
    funext u
    have hc : Commute (R.realGate S hS ha le_rfl u).R
        (auxHom ι (Fin d) (R.action q) + siteHom ι (Fin d) q) := by
      obtain ⟨y,rfl⟩ := exists_site_charge hS hh ht
      exact (R.realGate_charge S hS ha le_rfl u y).comm
    rw [show v u = _ from (R.realGate S hS ha le_rfl u).Trow_qv_of_comm hc 0,zero_sub,bn_translate]
  obtain ⟨hb,hb'⟩ : b 0 = qv q 0 ∧ HasDerivAt b (jv q (-1)) 0 :=
    cut_derivative R hS hP ha hh ht
  rw [he]
  constructor
  · simp only [hb]
    abel
  · let L := (Sh (-1) : Hs d ≃ₗᵢ[ℂ] Hs d).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    have hd : HasDerivAt (fun u => Sh (-1) (b u)) (Sh (-1) (jv q (-1))) 0 :=
      L.hasFDerivAt.comp_hasDerivAt _ hb'
    rw [map_sub,Sh_jv (-1) 0,zero_add]
    exact (hd.const_add _).sub hb'

end Origin

variable [NeZero (d-1)]

theorem fundamental_translation (hS : IsDefiningSU S) (hP : S.h = swapM)
    (hh : q.IsHermitian) (ht : trace q = 0) :
    rectangularRows S hS (0,0) 0 (qv q 0) = Sh (-1) (qv q 0) ∧
    HasDerivAt (fun u => rectangularRows S hS (0,0) u (qv q 0))
      (Sh (-1) (jv q (-1) - jv q 0)) 0 := by
  exact Origin.gate_derivative (exteriorRectangle (row_height ((0,0) : RowIndex d)) 1)
    hS hP _ hh ht

end Kpz.Profile.Cut
