import Kpz.Profile.ScatterGaugeSlots

/-!
# Maintaining separation during the motion

At one scale the new real rapidity is strictly increasing in the old
rapidity. Different scales remain in disjoint intervals throughout
the motion. This permits using any fixed finite number of copies of a
spatial increment in the same word.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily
open scoped ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut Cut.Contact Cut.Contact.Scales Optical

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {N δ t Z H T : ℝ}

lemma moved_strict {a b : RowLabel} (ha : Narrow a δ) (hb : Narrow b δ)
    (he : a.r = b.r) (hv : a.v < b.v) (ht : t ∈ Icc (0:ℝ) 1) :
    (moved a t).v < (moved b t).v := by
  have hp := a.positive
  have h₁ : 1 ≤ 1+t*a.v := le_add_of_nonneg_right (mul_nonneg ht.1 ha.low)
  have h₂ : 1 ≤ 1+t*b.v := le_add_of_nonneg_right (mul_nonneg ht.1 hb.low)
  have h₃ : t*a.r ≤ 1/8 :=
    (mul_le_of_le_one_left hp.le ht.2).trans (ha.size.trans ha.small)
  have h₄ : 0 < (1+t*a.v)*(1+t*b.v) - (t*a.r/2)^2 := by
    nlinarith [one_le_mul_of_one_le_of_one_le h₁ h₂,mul_nonneg ht.1 hp.le]
  unfold moved
  rw [div_lt_div_iff₀ (divisor_pos _ _) (divisor_pos _ _)]
  unfold divisor
  rw [← he]
  linarith only [mul_pos (sub_pos.mpr hv) h₄]

lemma moved_lower {a : RowLabel} (h : Narrow a δ) (h₀ : a.r/16 ≤ a.v)
    (ht : t ∈ Icc (0:ℝ) 1) :
    a.r / 32 ≤ (moved a t).v := by
  apply (le_div_iff₀ (divisor_pos a t)).mpr
  have h₁ : divisor a t ≤ 2 := by linarith only [(h.distortion ht).2,h.small]
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ a.positive.le,
    mul_nonneg ht.1 (show 0 ≤ a.v^2+a.r^2/4 by positivity)]

namespace Ruler

variable (P : Ruler d m Z δ)

lemma moved_ordered {u v : P.Slot → ℝ} (hu : ∀ j, u j ∈ Icc (1/16:ℝ) (1/8))
    (hv : ∀ j, v j ∈ Icc (1/16:ℝ) (1/8))
    {i j : P.Slot} (hij : i.1 < j.1) (ht : t ∈ Icc (0:ℝ) 1) :
    (moved (P.labels u i) t).v < (moved (P.labels v j) t).v := by
  have h₁ := P.band (v := u) (fun l =>
    ⟨le_trans (by norm_num) (hu l).1,(hu l).2⟩) i
  have h₂ := P.band (v := v) (fun l =>
    ⟨le_trans (by norm_num) (hv l).1,(hv l).2⟩) j
  have h₃ : (P.labels v j).r/16 ≤ (P.labels v j).v := by
    unfold labels
    linarith only [mul_le_mul_of_nonneg_right (hv j).1 (P.pos j.1).le]
  have h₄ := (le_abs_self _).trans (h₁.rapidity ht)
  have h₅ := moved_lower h₂ h₃ ht
  have hm : (1:ℝ) ≤ m := by exact_mod_cast P.levels
  refine lt_of_le_of_lt h₄ (lt_of_lt_of_le ?_ h₅)
  change P.width i.1/2 < P.width j.1/32
  linarith only [P.spacing i.1 j.1 hij,mul_le_mul_of_nonneg_right hm (P.pos i.1).le,P.pos i.1]

lemma ordered_injection (v : α × P.Slot → ℝ) (hv : ∀ j, v j ∈ Icc (1/16:ℝ) (1/8))
    (hi : Function.Injective v) (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Injective fun j : α × P.Slot =>
      (moved (P.labels (fun i => v (j.1,i)) j.2) t).v := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  have hh (c : α) (k : P.Slot) := hv (c,k)
  rcases lt_trichotomy i.1 j.1 with hlo|hw|hhi
  · exact False.elim ((P.moved_ordered (u := fun x => v (a,x))
      (v := fun x => v (b,x)) (hh a) (hh b) hlo ht).ne he)
  · have hn (c : α) (k : P.Slot) :=
      P.band (v := fun x => v (c,x)) (fun x => ⟨le_trans (by norm_num)
        (hv (c,x)).1,(hv (c,x)).2⟩) k
    have hr : (P.labels (fun x => v (a,x)) i).r = (P.labels (fun x => v (b,x)) j).r :=
      congrArg P.width hw
    apply hi
    rcases lt_trichotomy (v (a,i)) (v (b,j)) with h|h|h
    · exact False.elim ((moved_strict (hn a i) (hn b j) hr
        (by simp only [labels,hw];exact mul_lt_mul_of_pos_right h (P.pos _)) ht).ne he)
    · exact h
    exact False.elim ((moved_strict (hn b j) (hn a i) hr.symm
      (by simp only [labels,hw];exact mul_lt_mul_of_pos_right h (P.pos _)) ht).ne he.symm)
  exact False.elim ((P.moved_ordered (u := fun x => v (b,x))
    (v := fun x => v (a,x)) (hh b) (hh a) hhi ht).ne he.symm)

end Ruler
end Kpz.Profile.Gauge
