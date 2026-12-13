module

public import Quench.Thermal.Limit

/-!
# Stability of the first passage through a level

The approximating responses can oscillate. Local uniform convergence
rules out an early crossing, and a point strictly beyond the limiting
crossing guarantees a finite passage. Both the signal and the chosen
level may vary.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {g : ℝ → ℝ} {a t s : ℝ}

/-- First nonnegative time when the reading falls to the stated level.
Only cases with a nonempty sublevel set are used. -/
def firstPassage (g : ℝ → ℝ) (a : ℝ) := sInf {t | 0 ≤ t ∧ g t ≤ a}

theorem passage_le (ht : 0 ≤ t) (hg : g t ≤ a) : firstPassage g a ≤ t :=
  csInf_le ⟨0,fun _ hs => hs.1⟩ ⟨ht,hg⟩

theorem passage_hit (hc : Continuous g) (h₀ : a < g 0) (ht : 0 ≤ t) (hg : g t ≤ a) :
    0 < firstPassage g a ∧ g (firstPassage g a) = a ∧
      ∀ s ∈ Ico 0 (firstPassage g a), a < g s := by
  let p := firstPassage g a
  have hh : IsClosed {u | 0 ≤ u ∧ g u ≤ a} :=
    isClosed_Ici.inter (isClosed_le hc continuous_const)
  have hp : 0 ≤ p ∧ g p ≤ a :=
    hh.csInf_mem ⟨t,ht,hg⟩ ⟨0,fun _ hs => hs.1⟩
  have he : 0 < p := lt_of_le_of_ne hp.1 (fun h => h₀.not_ge (h.symm ▸ hp.2))
  obtain ⟨s,hs,heq⟩ := intermediate_value_Icc' hp.1 hc.continuousOn ⟨hp.2,h₀.le⟩
  have hs' : s = p := le_antisymm hs.2 (passage_le hs.1 heq.le)
  refine ⟨he,(congrArg g hs'.symm).trans heq,?_⟩
  intro u hu
  exact lt_of_not_ge fun h => hu.2.not_ge (passage_le hu.1 h)

theorem passage_exists (hc : Continuous g) (h₀ : a < g 0)
    (ha : 0 < a) (ht : Tendsto g atTop (𝓝 0)) :
    0 < firstPassage g a ∧ g (firstPassage g a) = a ∧
      ∀ s ∈ Ico 0 (firstPassage g a), a < g s := by
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop 0).and (ht.eventually (gt_mem_nhds ha))).exists
  exact passage_hit hc h₀ hs hs'.le

variable {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {A : ι → ℝ}

theorem passage_stable
    (hf : ∀ R : ℝ, 0 < R → TendstoUniformlyOn F g l (Icc 0 R))
    (ha : Tendsto A l (𝓝 a)) (hp : StrictAntiOn g (Ici 0)) (ht : 0 < t) (hg : g t = a) :
    Tendsto (fun i => firstPassage (F i) (A i)) l (𝓝 t) := by
  have hu (r : ℝ) (hr : t < r) : ∀ᶠ i in l, F i r < A i := by
    have hr' := ht.trans hr
    exact (hf r hr').tendsto_at (right_mem_Icc.mpr hr'.le)
      |>.eventually_lt ha ((hp ht.le hr'.le hr).trans_eq hg)
  apply tendsto_order.mpr
  constructor
  · intro a' ha'
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ha' ht)
    have h₁ := (max_lt_iff.mp hs).2
    have h₂ : a < g s := hg ▸ hp h₁.le ht.le hs'
    let ε := (g s - a)/2
    have hε : 0 < ε := half_pos (sub_pos.mpr h₂)
    filter_upwards [hu (t+1) (lt_add_one _),ha.eventually (gt_mem_nhds (lt_add_of_pos_right a hε)),
      Metric.tendstoUniformlyOn_iff.mp (hf s h₁) ε hε] with i hi hi' h
    refine (max_lt_iff.mp hs).1.trans_le (le_csInf ⟨t+1,by positivity,hi.le⟩ ?_)
    rintro u ⟨hu₀,hu'⟩
    by_contra! hsu
    have he := h u ⟨hu₀,hsu.le⟩
    rw [Real.dist_eq] at he
    have hh := hp hu₀ h₁.le hsu
    unfold ε at he hi'
    linarith [(abs_lt.mp he).1,(abs_lt.mp he).2]
  intro a' ha'
  obtain ⟨s,hs,hs'⟩ := exists_between ha'
  exact (hu s hs).mono fun i hi => (passage_le (ht.trans hs).le hi.le).trans_lt hs'

theorem passage_eventually
    (hf : ∀ R : ℝ, 0 < R → TendstoUniformlyOn F g l (Icc 0 R))
    (ha : Tendsto A l (𝓝 a)) (hp : StrictAntiOn g (Ici 0)) (ht : 0 < t) (hg : g t = a)
    (hc : ∀ᶠ i in l, Continuous (F i)) :
    ∀ᶠ i in l, 0 < firstPassage (F i) (A i) ∧ F i (firstPassage (F i) (A i)) = A i ∧
      ∀ s ∈ Ico 0 (firstPassage (F i) (A i)), A i < F i s := by
  have h₁ := hf (t+1) (by positivity)
  have h₂ := ha.eventually_lt (h₁.tendsto_at (left_mem_Icc.mpr (by positivity)))
    (hg ▸ hp le_rfl ht.le ht : a < g 0)
  have h₃ := (h₁.tendsto_at (right_mem_Icc.mpr (by positivity))).eventually_lt ha
    ((hp ht.le (show 0 ≤ t+1 by positivity) (lt_add_one _)).trans_eq hg)
  filter_upwards [h₂,h₃,hc] with i hi hi' hc'
  exact passage_hit hc' hi (by positivity) hi'.le

end Quench.Thermal
end
