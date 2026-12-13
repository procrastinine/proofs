import Kpz.Profile.ScatterFluctuation
import Kpz.LaxFamily.Exists
import Kpz.LaxFamily.Symmetries
import Kpz.Transport.CutFourier
import Kpz.LaxFamily.WedgeDual

/-!
# Response between two colour directions

At product trace an arbitrary traceless Hermitian probe is a linear
combination of generators. The adjoint representation makes the matrix
of their dynamical correlations scalar, with the same scalar for every
pair of directions after normalization by the equal-time form.
-/

noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Nonlinear

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum Kpz.CurrentBound
open Kpz.Lax Kpz.LaxFamily

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ}

private lemma mixed_form {n : ℕ} (S : Kpz.LaxFamily.Setting n d)
    (hP : S.h = swapM) (a b : Fin n → ℝ) (t : ℝ) (x : ℤ) {z : ℂ}
    (hz : corrMat S t x = z • 1) :
    ⟪qv (S.V.act a) x, U t (qv (S.V.act b) 0)⟫_ℂ =
      z * (∑ i, (a i : ℂ) * (b i : ℂ)) := by
  have he : (bondOf S).h = (swapBond d).h + ((0 : ℝ) : ℂ) • 1 := by
    change toCfg S.h = _
    rw [hP,toCfg_swapM,swapBond_h,Complex.ofReal_zero,zero_smul,add_zero]
  have hU : (bondOf S).U t = U t := Bond.U_eq_of_shift he t
  rw [← hU,Rep.act_eq_lc,Rep.act_eq_lc,inner_lc,hz]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.conj_ofReal]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The equal-time overlap of two charges multiplies the common
response at any time and displacement. -/
theorem mixed (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hr : rᴴ = r) (hr' : trace r = 0) (x y : ℤ) (t : ℝ) :
    ⟪qv r x, U t (qv q y)⟫_ℂ =
      (ct q t (x-y) : ℂ) * ⟪qv r 0, qv q 0⟫_ℂ := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  obtain ⟨a,rfl⟩ := Scatter.exists_site_charge hS hr hr'
  obtain ⟨b,rfl⟩ := Scatter.exists_site_charge hS hH ht
  obtain ⟨z,hz⟩ := corrMat_scalar S t (x-y)
  obtain ⟨w,hw⟩ := corrMat_scalar S 0 0
  have hshift : qv (S.V.act a) x = Sh y (qv (S.V.act a) (x-y)) := by
    rw [Sh_qv,sub_add_cancel]
  have hshift' : qv (S.V.act b) y = Sh y (qv (S.V.act b) 0) := by
    rw [Sh_qv,zero_add]
  have hchi := inner_qv_qv_self hH (0 : ℤ)
  have hA := mixed_form S hP a b 0 0 hw
  have hB := mixed_form S hP b b 0 0 hw
  rw [(swapBond d).U_zero] at hA hB
  rw [hshift,hshift',(swapBond d).U_Sh,(Sh y).inner_map_map,ct_eq hH,
      mixed_form S hP a b t _ hz,mixed_form S hP b b t _ hz,hA]
  have hχ : (chi (S.V.act b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chi_pos hH h0).ne'
  rw [div_mul_eq_mul_div,eq_div_iff hχ,← hchi,hB]
  ring

/-- Static overlaps of one-site probes with arbitrary colour
directions vanish across distinct sites. -/
theorem static (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hr : rᴴ = r) (hr' : trace r = 0) (x y : ℤ) :
    ⟪qv r x, qv q y⟫_ℂ =
      if x = y then ⟪qv r 0, qv q 0⟫_ℂ else 0 := by
  have h := mixed hd hH h0 ht hr hr' x y 0
  rw [(swapBond d).U_zero,ct_eq hH,← inner_qv_U_qv,(swapBond d).U_zero,
    Kpz.Transport.inner_qv_qv hH ht] at h
  have hχ : (chi q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chi_pos hH h0).ne'
  by_cases e : x = y <;> simpa [e,hχ] using h

end Kpz.Profile.Nonlinear
