import Kpz.ThermalPressure.Tilt

/-!
# Recovery of the complex fusion relation from the real-axis identities
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open scoped ComplexConjugate

def RealAxis (G : Family d) := ∀ i (u : ℝ), (G i u).im = 0

def Agrees (F G : Family d) : Prop := Remote fun i z => Jet.Strip.inside z → F i z = G i z

def AtAxis (P : RowIndex d → ℝ → Prop) :=
  Remote fun i z => ∀ u : ℝ, z = u → P i u

namespace AtAxis

variable {P Q : RowIndex d → ℝ → Prop}
lemma and (h : AtAxis P) (g : AtAxis Q) : AtAxis fun i u => P i u ∧ Q i u :=
  (Remote.and h g).mono fun _ _ he u hu => ⟨he.1 u hu,he.2 u hu⟩
lemma mono (h : AtAxis P) (g : ∀ i u, P i u → Q i u) : AtAxis Q :=
  Remote.mono h fun i _ he u hu => g i u (he u hu)
end AtAxis

lemma Hol.identity {F G : Family d} (h : Hol F) (g : Hol G)
    (he : AtAxis fun i u => F i u = G i u) : Remote fun i z => F i z = G i z :=
  h.ext g (Remote.mono he fun _ _ he u hu => hu.symm ▸ he u hu)

variable {F G : Family d}

lemma Agrees.edge (he : Agrees F G) (h : Hol F) (hr : RealAxis G) :
    AtAxis fun i u => rim F i u = (edgeValue G i u : ℂ) := by
  have hr' : Remote fun i z => ∀ u : ℝ, z = u → (F i z).im = 0 := by
    refine Remote.mono he fun i z hg u hu => ?_
    subst z
    rw [hg (inside_real u),hr]
  refine (Remote.nearby (Remote.and he (h.reflection hr'))).mono ?_
  intro i z h₁ u hu
  subst z
  have hg := h₁ i (self_touching _).1 (self_touching _).2
  have h₂ := hg (u+tip) (by simpa using tip_small)
  have h₃ := hg (u-tip) (by simpa [sub_eq_add_neg] using tip_small)
  have ha := h₂.2
  rw [map_add, Complex.conj_ofReal,show conj tip = -tip by rw [tip,map_div₀,map_ofNat,Complex.conj_I,neg_div],
    ←sub_eq_add_neg] at ha
  have hx : (F i (u+tip) + F i (u-tip)).im = 0 := by rw [ha];simp
  change rim F i u = (((G i (u+tip)).re + (G i (u-tip)).re:ℝ):ℂ)
  rw [rim,←h₂.1 (inside_top u),←h₃.1 (inside_bottom u)]
  exact Complex.ext (by simp) (hx.trans (Complex.ofReal_im _).symm)

lemma Agrees.neighbours (he : Agrees F G) (hr : RealAxis G) :
    AtAxis fun i u => hor F i u = (horizontal (realPart G) i u : ℂ) ∧
      ver F i u = (vertical (realPart G) i u : ℂ) := by
  refine (Remote.around he).mono ?_
  intro i z h u hu
  subst z
  have hg (j : RowIndex d) (hj : touching i j) :
      F j u = (realPart G j u:ℂ) := by
    rw [h j hj (inside_real u)]
    exact Complex.ext rfl ((hr j u).trans (Complex.ofReal_im _).symm)
  rw [hor,ver,horizontal,vertical,Complex.ofReal_sum,Complex.ofReal_sum]
  exact ⟨Finset.sum_congr rfl fun j hj => hg j (hor_touching _ _ hj),
    Finset.sum_congr rfl fun j hj => hg j (ver_touching _ _ hj)⟩

end Kpz.ThermalPressure
