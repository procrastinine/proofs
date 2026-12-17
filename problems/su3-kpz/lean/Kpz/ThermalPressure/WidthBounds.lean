import Kpz.ThermalPressure.GreenLeading

/-!
# Width bounds are preserved by the two neighbour sums
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


/-- Bounds before spending a power of the width using `s ≤ U`.
The same power of the rapidity scale occurs in both estimates. -/
structure WidthBounds (q : ℕ) (F : Family d) : Prop where
  size : Growth 2 q F
  step : Growth 1 q (forward F)

variable {p q : ℕ} {F G : Family d}

namespace WidthBounds

lemma from_tail (h : ∀ a : Jet.Plane d, TailBound q (fun n => F (a,n))) : WidthBounds q F :=
  ⟨Growth.from_tail h,Growth.from_step h⟩

lemma zero (q : ℕ) : WidthBounds q (0 : Family d) := by
  have e : forward (0 : Family d) = 0 := by funext i z;simp [forward]
  exact ⟨Growth.zero _ _,by rw [e]; exact Growth.zero _ _⟩

lemma add (h : WidthBounds q F) (g : WidthBounds q G) : WidthBounds q (F+G) := by
  have e : forward (F+G) = forward F + forward G := by funext i z;simp [forward];abel
  exact ⟨h.size.add g.size,by rw [e];exact h.step.add g.step⟩

lemma sub (h : WidthBounds q F) (g : WidthBounds q G) : WidthBounds q (F-G) :=
  ⟨h.size.sub g.size,by rw [forwards_sub];exact h.step.sub g.step⟩

lemma smul (h : WidthBounds q F) (c : ℂ) : WidthBounds q (c • F) :=
  ⟨h.size.smul c,by rw [forwards_smul];exact h.step.smul c⟩

lemma relax (h : WidthBounds q F) (hp : p ≤ q) : WidthBounds p F :=
  ⟨h.size.relax hp (by omega),h.step.relax hp (by omega)⟩

lemma sum {ι : Type} (s : Finset ι) (f : ι → Family d)
    (h : ∀ a ∈ s, WidthBounds q (f a)) : WidthBounds q (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma vertical (h : WidthBounds q F) : WidthBounds q (ver F) := by
  refine ⟨h.size.ver,h.step.ver.congr (Remote.all fun ⟨a,n⟩ z => ?_)⟩
  rw [ver_eq,forward,ver_eq,ver_eq,← Finset.sum_sub_distrib]
  rfl

/-- At width one the extra term is the value there, since the
missing neighbour is the constant boundary value zero. -/
lemma horizontal (h : WidthBounds q F) : WidthBounds q (hor F) := by
  let edge : Family d := fun i z => if i.2 = 0 then F i z else 0
  have he : Growth 1 q edge := by
    obtain ⟨C,hC,h⟩ := h.size
    refine ⟨C,hC,h.mono fun ⟨a,n⟩ z he => ?_⟩
    cases n
    · simpa [width,edge] using he
    · rename_i n
      simp only [edge,Nat.succ_ne_zero,ite_false,norm_zero]
      have hw := width_pos (a,n+1)
      have hs := zero_lt_one.trans_le (scale_one (a,n+1) z)
      positivity
  refine ⟨h.size.hor,(h.step.hor.add he).congr (Remote.all fun ⟨a,n⟩ z => ?_)⟩
  simp only [Pi.add_apply,forward,hor_eq]
  cases n <;> simp [edge] <;> abel

lemma charge (h : WidthBounds q F) (g : WidthBounds q G) :
    WidthBounds q (ThermalPressure.charge F G) := (h.vertical.sub h.horizontal).add g

end WidthBounds


end Kpz.ThermalPressure
