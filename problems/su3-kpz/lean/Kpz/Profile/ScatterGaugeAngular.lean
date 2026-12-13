import Kpz.Profile.ScatterGaugeDrift

/-!
# Uniform regularity of the angular density

For a small shear a and a rapidity v the regular parameter is
t = a(1+|v|). Compactifying the rapidity in these coordinates gives
a smooth expression, even at the two infinite directions. The factor
removed from the density is (1+|v|)^(-5).
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

namespace Angular

abbrev Coordinates := ℝ × ℝ × Direction

def disk (D : Set Direction) : Set Coordinates :=
  Icc (-(1/4)) (1/4) ×ˢ Icc (1/4) 4 ×ˢ D

def normSquare (p : Coordinates) :=
  p.2.2.1^2 + (p.2.1*p.2.2.2)^2/4

def scale (p : Coordinates) :=
  (1+p.1*p.2.2.1)^2 + (p.1*p.2.1*p.2.2.2)^2/4

def density (C : Cutoff) (d : ℕ) (p : Coordinates) :=
  let y := p.2.1
  let z := p.2.2.1
  let w := p.2.2.2
  let b := scale p
  let u := normSquare p
  2*(z+p.1*u)*y^2/(π*d*u^3) *
    ((4*b/y-3*y*w^2/u)*deriv C.c (y/b) + deriv (deriv C.c) (y/b)) / b^2

lemma normSquare_pos {p : Coordinates} (hp : p ∈ disk directions) : 0 < normSquare p := by
  have hy : 0 < p.2.1 := by linarith [hp.2.1.1]
  by_cases h : p.2.2.1 = 0
  · have hw : p.2.2.2 = 1 := by
      simpa only [Set.mem_ofPred,h,abs_zero,zero_add] using hp.2.2.2
    unfold normSquare
    rw [hw]
    positivity
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity)

lemma scale_pos {p : Coordinates} (hp : p ∈ disk directions) : 0 < scale p := by
  have h₁ := abs_le.mpr hp.1
  have h₂ := abs_le.mpr hp.2.2.1.1
  have h₃ : |p.1*p.2.2.1| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans h₁
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith [(abs_le.mp h₃).1]))
    (by positivity)

lemma smooth (C : Cutoff) {p : Coordinates} (hp : p ∈ disk directions) :
    ContDiffAt ℝ ∞ (density C d) p := by
  have ht : ContDiffAt ℝ ∞ scale p := by unfold scale;fun_prop
  have hu : ContDiffAt ℝ ∞ normSquare p := by unfold normSquare;fun_prop
  have hy : 0 < p.2.1 := by linarith [hp.2.1.1]
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hb := scale_pos hp
  have hx := normSquare_pos hp
  have hc := cutoff_first C
  have hc' := cutoff_second C
  unfold density
  dsimp only
  fun_prop (disch := positivity)

theorem derivative_bound (C : Cutoff) (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y ∈ Icc (1/4:ℝ) 4, ∀ θ ∈ directions, ∀ t : ℝ, |t| ≤ 1/4 →
      |density C d (t,y,θ) - density C d (0,y,θ)| ≤ B*|t| := by
  have h : IsCompact directions :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (continuous_fst.abs.add continuous_snd) continuous_const)
  have hh : IsCompact (disk directions) := isCompact_Icc.prod (isCompact_Icc.prod h)
  obtain ⟨b,hb⟩ := hh.exists_bound_of_continuousOn
    (f := fderiv ℝ (density C d)) (fun p hp =>
      ((smooth (d := d) C hp).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  refine ⟨max 1 b,le_max_left _ _,?_⟩
  intro y hy θ hθ t ht
  have he : disk {θ} ⊆ disk directions :=
    fun _ hz => ⟨hz.1,hz.2.1,(singleton_subset_iff.mpr hθ) hz.2.2⟩
  have hc : Convex ℝ (disk {θ}) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_singleton θ))
  have hp : (t,y,θ) ∈ disk {θ} := ⟨abs_le.mp ht,hy,rfl⟩
  have hq : (0,y,θ) ∈ disk {θ} := ⟨by norm_num,hy,rfl⟩
  have hr := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun p h => (smooth (d := d) C (he h)).differentiableAt (by simp))
    (fun p h => (hb _ (he h)).trans (le_max_right 1 b)) hq hp
  simpa [Prod.norm_def,Real.norm_eq_abs] using hr

end Angular
end Kpz.Profile.Gauge
