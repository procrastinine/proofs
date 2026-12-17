import Kpz.ThermalPressure.Dispersion
import Kpz.ThermalPressure.Nonlinear

/-!
# Joint outer expansions for the pressure and its first two variations
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F G : Family d} {p q : ℕ} {J : ℂ}

structure Far (F : Family d) : Prop where
  hol : Hol F
  size : Growth 2 4 F

structure Outer (F : Family d) (J : ℂ) : Prop where
  hol : Hol F
  error : Growth 2 5 (F-J • leading)

lemma Far.add (h : Far F) (g : Far G) : Far (F+G) :=
  ⟨h.hol.add g.hol,h.size.add g.size⟩

lemma Far.sub (h : Far F) (g : Far G) : Far (F-G) :=
  ⟨h.hol.sub g.hol,h.size.sub g.size⟩

lemma Far.smul (h : Far F) (c : ℂ) : Far (c • F) := ⟨h.hol.smul _,h.size.smul _⟩

lemma Far.sum {ι : Type} (s : Finset ι) (f : ι → Family d)
    (h : ∀ a ∈ s, Far (f a)) : Far (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨Hol.const fun _ => 0,Growth.zero _ _⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma Far.ver (h : Far F) : Far (ver F) := ⟨h.hol.ver,h.size.ver⟩
lemma Far.hor (h : Far F) : Far (hor F) := ⟨h.hol.hor,h.size.hor⟩

lemma Outer.far (h : Outer F J) : Far F := by
  refine ⟨h.hol,?_⟩
  simpa using (h.error.relax (r:=2) (s:=4) (by decide) (by decide)).add
    ((leading_growth d).smul J)

lemma Outer.logp (h : Outer F J) : Outer (logp F) J := by
  have hg := h.far.size
  refine ⟨h.hol.logp hg (by decide),?_⟩
  exact (((hg.log_tail (by decide)).relax (r:=2) (s:=5) (by decide) (by decide)).add h.error).congr
    (Remote.all fun _ _ => by simp only [Pi.add_apply,Pi.sub_apply];abel)

lemma ConeBound.outer (h : ConeBound F J) :
    ∃ Y, Outer Y J ∧ Remote fun i z => Jet.Strip.inside z → Y i z = F i z := by
  obtain ⟨Y,C,L,hc,he⟩ := h
  have hh := (Remote.cone_far d L).mono fun i z h => he i z h.1 h.2
  exact ⟨Y,⟨hh.mono fun _ _ h => h.1,⟨C,hc,hh.mono fun _ _ h => h.2.2⟩⟩,
    hh.mono fun _ _ h => h.2.1⟩

def jets (Z : ℝ → Family d) (t : ℝ) : Fin 3 → Family d :=
  ![(fun i z => Complex.log (Z t i z)),first Z t,second Z t]

lemma extend_outer {Z : ℝ → Family d} {t : ℝ} {e : Fin 3 → ℂ}
    (h : ∀ j, ConeBound (profile Z t j) (e j)) :
    ∃ F : Fin 3 → Family d, (∀ j, Outer (F j) (e j)) ∧
    Remote fun i z => Jet.Strip.inside z → ∀ j, F j i z = jets Z t j i z := by
  choose Y hy he using fun j => (h j).outer
  let F : Fin 3 → Family d := ![logp (Y 0),Y 1,Y 2]
  refine ⟨F,fun j => ?_,?_⟩
  · fin_cases j
    · exact (hy 0).logp
    · exact hy 1
    · exact hy 2
  refine (Remote.finite_all (R:=fun j i z => Jet.Strip.inside z →
    Y j i z = profile Z t j i z) he).mono fun i z hz hw j => ?_
  fin_cases j
  · change Complex.log (1+Y 0 i z) = Complex.log _
    have ha : Y 0 i z = Z t i z - 1 := hz 0 hw
    rw [ha,add_sub_cancel]
  · exact hz 1 hw
  · exact hz 2 hw

end Kpz.ThermalPressure
