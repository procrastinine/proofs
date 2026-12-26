import Kpz.Fibre.Fields
import Kpz.ThermalHierarchy.ZeroAtom

/-!
# Local conservation and the zero-frequency atom

A density whose time derivative is a difference of translates gives a
fixed vector in the zero-momentum fibre. Its overlap with a current then
bounds the zero-frequency mass from below.
-/

noncomputable section

open Kpz.Fibre Matrix MeasureTheory
open scoped InnerProductSpace

namespace Kpz.Setting.Bond

variable {d : ℕ} [NeZero d] (η : Bond d) {w x : Hs d}

/-- A spatial difference is invisible to the zero-momentum correlation sum. -/
lemma phi_gradient (hw : w ∈ L0 d) (hx : x ∈ Loc d) (n : ℤ) (s : ℝ) :
    η.phi w (Sh n x - x) 0 s = 0 := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ x, η.phi_add_right hw (Sh_mem_Loc hx n)
    (Submodule.smul_mem _ _ hx), η.phi_Sh_right, η.phi_smul_right]
  simp [Kpz.Setting.ph]

theorem fixed_of_gradient (hw : w ∈ L0 d) {b : Kf d} (hb : HasFib 0 w (b : Hs d))
    (hx : x ∈ Loc d) {n : ℤ} (h : η.Kfun w = Sh n x - x) (t : ℝ) :
    η.Uf t 0 b = b := by
  have hd (s : ℝ) : HasDerivAt (fun u => η.phi w w 0 u) 0 s := by
    have hs := η.hasDerivAt_phi_right hw hw.1 0 s
    rwa [h, η.phi_gradient hw hx, mul_zero] at hs
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [← η.inner_Uf hw hw.1 hb hb, ← η.inner_Uf hw hw.1 hb hb, η.Uf_zero,
    one_apply_eq_self] at hc
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_of_norm_eq (η.norm_Uf t 0 b), hc, norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, sub_self]

/-- The overlap can be evaluated as a finite sum of static local inner products. -/
theorem current_atom_of_gradient {q : Matrix (Fin d) (Fin d) ℂ} (hc : η.Conserves q)
    (hw : w ∈ L0 d) (hx : x ∈ Loc d) {n : ℤ} (h : η.Kfun w = Sh n x - x)
    (hov : η.phi w (η.xv q) 0 0 ≠ 0) : 0 < (η.Ik q 0).real {0} := by
  obtain ⟨N, hN⟩ := hw.1
  let b := fibK 0 w
  have hb : HasFib 0 w (b : Hs d) := hasFib_local 0 hN hw.2
  have hf := η.fixed_of_gradient hw hb hx h
  rw [← η.inner_Uf hw (η.xv_mem_L0 hc).1 hb (η.hasFib_xv hc 0), η.Uf_zero,
    one_apply_eq_self] at hov
  have hproj := (η.specRes_Pk 0).fixed_zero hf
  rw [Measure.real, η.Ik_eq hc 0 (measurableSet_singleton _), ENNReal.toReal_ofReal (sq_nonneg _)]
  apply sq_pos_of_ne_zero
  apply norm_ne_zero_iff.mpr
  intro he
  apply hov
  rw [← hproj, (η.specRes_Pk 0).inner_proj_left (measurableSet_singleton _), he, inner_zero_right]

end Kpz.Setting.Bond
