import Kpz.ThermalPressure.End

/-!
# The coefficient of the Green function from exact harmonic balance
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


/-- The normalization includes the factor 2π, as in the source polynomial. -/
def greenFamily (i : RowIndex d) := fundamental i.1 i.2

lemma green_hol (d : ℕ) : Hol (greenFamily (d:=d)) := by
  apply Hol.layers
  intro a
  exact (Orbit.seed a).order.analytic.mono fun n _ h =>
    (analyticAt_const (v:=(massFactor a n:ℂ))).fun_mul h

lemma green_bound (a : Jet.Plane d) (j : ℕ) :
    TailBound (4+j) (fun n => species greenFamily j (a,n)) :=
  (Orbit.seed a).order.mass_derivative a j

/-- Replacing the horizontal neighbours by the two vertical translates
in rapidity factors out exactly the mass of the node. -/
lemma harmonic_mass (a : Jet.Plane d) (n : ℕ) (z : ℂ) :
    (ver harmonic - hor harmonic : Family d) (a,n) z =
      (massFactor a n:ℂ)*reduced d (fun j => (ver harmonic - rim harmonic : Family d) (a,j)) n z := by
  have h : (1-(base (a,n):ℂ)) * (ver harmonic (a,n) z - hor harmonic (a,n) z) =
      ver harmonic (a,n) z - rim harmonic (a,n) z := by
    have ht := harmonic_exact (a,n) z
    unfold defect at ht
    linear_combination ht
  have hn := Complex.ofReal_ne_zero.mpr (size_pos d n).ne'
  rw [reduced,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,← h,← mul_div_assoc,
    ← mul_assoc,mass_complement,mul_div_cancel_left₀ _ hn]

lemma harmonic_orbit (a : Jet.Plane d) :
    Orbit d (fun n => (ver harmonic - rim harmonic : Family d) (a,n)) (-2/(d:ℂ)) := by
  have hv : Orbit d (∑ b ∈ adjacent a, ((amplitude b:ℂ)/d) • view (seed d) b)
      (∑ b ∈ adjacent a, ((amplitude b:ℂ)/d)*1) :=
    Orbit.sum fun b _ => (Orbit.seed b).smul _
  have h := (Orbit.seed a).smul ((amplitude a:ℂ)/d)
  have ht := hv.sub ((h.shift tip).add (h.shift (-tip)))
  simp only [mul_one,←Finset.sum_div,adjacent_area] at ht
  rw [show (2*(amplitude a:ℂ)-2)/d - (amplitude a / (d:ℂ) + amplitude a / d) =
      -2 / (d:ℂ) by ring] at ht
  convert ht using 1
  funext n z
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,ver_eq,rim,
    harmonic,smul_eq_mul,sub_eq_add_neg]

theorem harmonic_remainder (a : Jet.Plane d) :
    TailBound 5 (fun n =>
      (ver harmonic - hor harmonic - (-2/(d:ℂ)) • greenFamily : Family d) (a,n)) := by
  refine ((harmonic_orbit a).difference a).mass a |>.congr (Large.of_forall fun n z => ?_)
  change _ = (ver harmonic - hor harmonic : Family d) (a,n) z - (-2/d:ℂ) * greenFamily (a,n) z
  rw [harmonic_mass]
  simp only [Pi.sub_apply,Pi.smul_apply,greenFamily,fundamental,smul_eq_mul]
  ring


end Kpz.ThermalPressure
