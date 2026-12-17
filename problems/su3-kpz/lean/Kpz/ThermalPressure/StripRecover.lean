import Kpz.ThermalPressure.StripContact

/-!
# Quantitative recovery on every aperture between a half and the full strip
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet Set ThermalHierarchy

lemma boundary_error :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ {C : ℝ} {f : ℂ → ℂ},
      Strip.Bounds f t C → ∀ {A B : ℝ}, LinearTest (Strip.sides f t) A →
      LinearTest (fun x : ℝ => (f x).re) B →
      ∀ {g : ℝ → ℝ}, Integrable (fun x => g x * (1+|x|)) →
        |(∫ x, g x * Jet.extend (Strip.sides f t) x) - ∫ x : ℝ, g x * (f x).re| ≤
          D*(1-t)*A*linearMass g := by
  obtain ⟨D,hD,hd⟩ := aperture_correction
  refine ⟨D,hD,fun t ht C f hf A B ha hb g hg => ?_⟩
  have hm := ha.nonneg
  have ht' := sub_nonneg.mpr ht.2
  have hu : LinearTest (Jet.extend (Strip.sides f t)) (D*(1-t)*A+B) := by
    refine ⟨add_nonneg (by positivity) hb.nonneg,extend_measurable ha.measurable,fun x => ?_⟩
    rw [add_mul]
    exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add (hd t ht hf ha x) (hb.growth x))
  rw [←integral_sub (hu.integrable hg) (hb.integrable hg),←Real.norm_eq_abs]
  have hi : Integrable (fun x => |g x| * (1+|x|)) := by
    simpa only [abs_mul, show ∀ x : ℝ, |(1+|x|)| = 1+|x| from fun _ => abs_of_pos (by positivity)]
      using hg.abs
  refine (norm_integral_le_of_norm_le (hi.const_mul (D*(1-t)*A)) ?_).trans_eq ?_
  · refine .of_forall fun x => ?_
    rw [←mul_sub,Real.norm_eq_abs,abs_mul,mul_left_comm (D*(1-t)*A)]
    exact mul_le_mul_of_nonneg_left (hd t ht hf ha x) (abs_nonneg _)
  · rw [integral_const_mul,linearMass]

theorem Reproduces.recover (c : Flows) (r : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ {C : ℝ} {f : ℂ → ℂ},
      Strip.Bounds f t C → ∀ {A B : ℝ}, LinearTest (Strip.sides f t) A →
      LinearTest (fun x : ℝ => (f x).re) B →
      ∀ {p g : ℝ → ℝ}, Integrable (fun x => p x * (1+|x|)) →
      Integrable (fun x => g x * (1+|x|)) → ∀ (active : Prop) [Decidable active],
      Reproduces p g (if active then stripProfile c r else 0) →
      |(∫ x, p x * (Strip.sides f t x - 2*(f x).re)) -
        (∫ x : ℝ, (g x-2*p x)*(f x).re) - (if active then observation c r f else 0)| ≤
        D*(1-t)*A*(linearMass g + if active then 1 else 0) := by
  obtain ⟨D,hD,hd⟩ := boundary_error
  obtain ⟨E,hE,he⟩ := contact_correction c r
  refine ⟨max D E,le_max_of_le_left hD,fun t ht C f hf A B ha hb p g hp hg a _ h => ?_⟩
  have hk : Integrable (fun x => (if a then stripProfile c r else 0) x * (1+|x|)) := by
    split
    · exact stripProfile_linear c r
    simp
  have hw := h.linear ha hp hg hk
  have hm := ha.nonneg
  have ht' := sub_nonneg.mpr ht.2
  have hp' := hb.integrable hp
  conv_lhs => simp only [mul_sub,sub_mul,mul_assoc,mul_left_comm (p _) 2]
  rw [integral_sub (ha.integrable hp) (hp'.const_mul _),integral_sub (hb.integrable hg)
    (hp'.const_mul _),hw]
  rw [show ∀ a b c d e : ℝ, a+b-c-(d-c)-e = (a-d)+(b-e) by intros;ring]
  rw [mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (hd t ht hf ha hb hg).trans (by
      have hx := linearMass_nonneg g
      gcongr
      exact le_max_left _ _)
  split
  · rw [mul_one]
    exact (he t ht hf ha).trans (by gcongr; exact le_max_right _ _)
  simp

end Kpz.ThermalPressure
