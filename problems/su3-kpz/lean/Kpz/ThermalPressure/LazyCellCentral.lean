import Kpz.ThermalPressure.LazyCellSilent
import Kpz.ThermalPressure.LazyCellCasimir

/-!
# A power of a tracial channel has no silent adjoint copy
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

open Kpz.Yangian Kpz.Rows Kpz.Rows.Gate Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian.Cells

variable {d m j : ℕ} [NeZero d] {R : Gate α d}

local notation "C" => Kpz.ThermalCurrent.Quadratic.singleton


open scoped ComplexOrder
open Kpz.ThermalCurrent.Reach Kpz.ThermalTransport

variable {N : ℕ} {A : Fin N → Matrix α α ℂ} {P : Fin N → One d} {U : ℝ}

lemma projected_charge [NeZero m]
    (hR : ∀ i, Commute R.R (auxHom α (Fin d) (A i) + siteHom α (Fin d) (P i)))
    (hg : AdjointGap R A U) (hu : 0 ≤ U)
    {F : Module.End ℂ (Matrix α α ℂ)} (hf : TraceProjection (silent (cellGate R m)) F)
    (i : Fin N) : F (A i) = 0 := by
  let X := F (A i)
  have hx : X ∈ silent (cellGate R m) := hf.mem _
  have he := size_silent.mpr hx
  have hF (j : Fin N) :
      ∀ Y, F (adM (A j) Y) = adM (A j) (F Y) :=
    hf.commutator silent_star (silent_stable (rotate_group (hR j) m))
  have hw := sum_gap m hR hg hu F hF (Submodule.subset_span (Set.mem_range_self i))
  change hn (∑ j ∈ range m, (C R ^ j) X) ≤ U * ((m+1:ℝ)*size (cellGate R m) X) at hw
  rw [he,mul_zero,mul_zero] at hw
  have hz := hn_eq_zero (le_antisymm hw (hn_nonneg _))
  have h0 : trace (A i * Xᴴ) = 0 := by
    have hsum := congrArg (fun Y => trace (A i * Yᴴ)) hz
    simp only [conjTranspose_zero,Matrix.mul_zero,trace_zero,Matrix.conjTranspose_sum,
      Matrix.mul_sum,trace_sum] at hsum
    rw [sum_congr rfl (g:=fun _ => trace (A i * Xᴴ))
      (fun j hj => trace_orbit (hR i) he (mem_range.mp hj).le),sum_const,card_range,
      nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne m))
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff,trace_mul_comm,
    hf.pair _ _ (silent_star X hx)]
  exact h0

theorem cell_central [NeZero m]
    (hR : ∀ i, Commute R.R (auxHom α (Fin d) (A i) + siteHom α (Fin d) (P i)))
    (hg : AdjointGap R A U) (hu : 0 ≤ U)
    (hx : X ∈ silent (cellGate R m)) (i : Fin N) : Commute (A i) X := by
  obtain ⟨F,hF⟩ := (silent_star (R:=cellGate R m)).projection
  have h := hF.residual silent_star silent_mul (silent_stable (rotate_group (hR i) m)) hx
  rwa [projected_charge hR hg hu hF i,sub_zero] at h

theorem cell_kernel [NeZero m] {S : Tensor α d}
    (hR : ∀ i, Commute R.R
      (auxHom α (Fin d) (spins S i) + siteHom α (Fin d) (spins (definingSite d) i)))
    (hg : AdjointGap R (spins S) U) (hu : 0 ≤ U)
    (hh : size (cellGate R m) X = 0)
    (he : laplace S X = ((2*(d:ℝ):ℝ):ℂ) • X) : X = 0 := by
  have hc (i j : Fin d) : adM (S i j) X = 0 := by
    have h := cell_central hR hg hu (size_silent.mp hh) (finProdFinEquiv (i,j))
    rw [spins_entry] at h
    exact sub_eq_zero.mpr h.eq
  have h : laplace S X = 0 := by simp [laplace_apply,hc]
  rw [he] at h
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  exact (smul_eq_zero.mp h).resolve_left (by push_cast; exact mul_ne_zero (by norm_num) hd)


end OddCell

end Kpz.ThermalPressure.HalfLine

