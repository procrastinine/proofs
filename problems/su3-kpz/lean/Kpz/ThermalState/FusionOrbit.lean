import Kpz.ThermalState.FusionConstruct

/-!
# An exact finite combination of translates of the fundamental Green function
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


abbrev ScalarField := ℕ → ℂ → ℂ

def view (F : Layers d) (a : Jet.Plane d) : ScalarField :=
  fun n z => read z (F n a)

/-- All linear combinations of translates of the seed solution.
The second argument records the sum of the coefficients. -/
inductive Orbit (d : ℕ) : ScalarField → ℂ → Prop
  | zero : Orbit d 0 0
  | seed (a : Jet.Plane d) : Orbit d (view (Fusion.seed d) a) 1
  | add {f g : ScalarField} {x y : ℂ} :
      Orbit d f x → Orbit d g y → Orbit d (f + g) (x + y)
  | smul {f : ScalarField} {x : ℂ} :
      Orbit d f x → ∀ c : ℂ, Orbit d (c • f) (c*x)
  | shift {f : ScalarField} {x : ℂ} :
      Orbit d f x → ∀ v : ℂ, Orbit d (fun n z => f n (z+v)) x

namespace Orbit

lemma sub {f g : ScalarField} {x y : ℂ}
    (hf : Orbit d f x) (hg : Orbit d g y) : Orbit d (f-g) (x-y) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

lemma sum {ι : Type} {s : Finset ι} {f : ι → ScalarField} {x : ι → ℂ}
    (h : ∀ i ∈ s, Orbit d (f i) (x i)) : Orbit d (∑ i ∈ s, f i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (d := d))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Orbit

def Total (F : Layers d) (c : ℂ) := ∀ a, Orbit d (view F a) c

lemma adjacent_area (a : Jet.Plane d) :
    ∑ b ∈ adjacent a, (amplitude b:ℂ) = 2*(amplitude a:ℂ) - 2 := by
  simp_rw [←area_eq]
  rw [across_adjacent a (area d) (by simp [area]) (by simp [area])]
  unfold area
  push_cast;ring

namespace Total

variable {F G : Layers d} {c r : ℂ}

lemma zero : Total (0 : Layers d) 0 := by
  intro a
  have he : view (0 : Layers d) a = 0 := by funext n z; simp [view]
  rw [he]
  exact Orbit.zero

lemma seed : Total (Fusion.seed d) 1 := Orbit.seed

lemma point (d b m : ℕ) : Total (Fusion.point d b m) 0 := by
  intro a
  have he : view (Fusion.point d b m) a = 0 := by
    funext n z
    rw [view,Fusion.point]
    split <;> simp [read_origin]
  rw [he]
  exact Orbit.zero

lemma add (h : Total F c) (g : Total G r) : Total (F+G) (c+r) := by
  intro a
  convert (h a).add (g a) using 1
  funext n z
  simp [view]

lemma sub (h : Total F c) (g : Total G r) : Total (F-G) (c-r) := by
  intro a
  convert (h a).sub (g a) using 1
  funext n z
  simp [view]

lemma smul (h : Total F c) (r : ℂ) : Total (r • F) (r*c) := by
  intro a
  convert (h a).smul r using 1
  funext n z
  simp [view]

lemma across (h : Total F c) : Total (each (Fusion.across d) F) (2*c) := by
  intro a
  rw [two_mul]
  convert ((h a).shift tip).add ((h a).shift (-tip)) using 1
  funext n z
  simp [view,each_apply,across_apply,read_Z,sub_eq_add_neg]

lemma lateral (h : Total F c) : Total (each (Fusion.lateral d) F) (2*c) := by
  intro a
  have he := Orbit.sum (s := adjacent a) (fun b _ => (h b).smul (amplitude b:ℂ))
  have hx := ((h.across a).smul (amplitude a:ℂ)).sub he
  rw [←Finset.sum_mul,adjacent_area] at hx
  convert hx using 1
  · funext n z
    simp [view,each_apply,across_apply,lateral_apply,Finset.sum_apply]
  · ring

end Total

end Kpz.ThermalState.Fusion
