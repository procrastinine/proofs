module

public import Quench.Rapidities.Limit

/-!
# Uniformity over the full interval of twists
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem CriticalKernel.uniform (g : CriticalKernel ξ K R m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, |c| ≤ 1/2 → ∀ u : Fin n → ℝ, ∀ z,
      Filled ξ K R u z c → |bareTerm ξ u - twistTerm m c| ≤ ε := by
  by_contra hh
  rw [Filter.not_eventually,frequently_atTop] at hh
  push Not at hh
  choose N hN C hC U Z hF hE using hh
  have hn : Tendsto N atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono fun _ hi => hi.trans (hN _))
  obtain ⟨c,_,φ,hφ,hc⟩ := (isCompact_Icc (a := -(1/2:ℝ)) (b := 1/2)).tendsto_subseq
    (x := C) (fun i => abs_le.mp (hC i))
  have h : Fills ξ K R atTop (N ∘ φ) (fun i => U (φ i)) (Z ∘ φ) (C ∘ φ) :=
    ⟨hn.comp hφ.tendsto_atTop,.of_forall (fun i => hF (φ i)),.of_forall (fun i => hC (φ i))⟩
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (h.error_limit g hc) ε hε).exists
  rw [Real.dist_eq,sub_zero] at hi
  exact (hE (φ i)).not_ge hi.le

/-- The spectral identification uses the twist, in turns, as argument.
On a model with loop weight `w` this means `α n c` is evaluated at
`w = 2 cos(π c)`. No roots are needed at the endpoints. -/
def Branch (ξ K R : ℝ → ℝ) (h : ℝ) (α : ℕ → ℝ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ContinuousOn (α n) (Set.Icc (-(1/2)) (1/2)) ∧
    ∀ c : ℝ, |c| < 1/2 → ∃ u : Fin n → ℝ, ∃ z, Filled ξ K R u z c ∧
      α n c = 2*π*h*∑ j, ξ (u j)

def bulk (ξ : ℝ → ℝ) (δ h : ℝ) := 2 - 4*π*δ*h*(∫ x, ξ x * density x)

def velocity (δ h : ℝ) := π*δ*h/2

def shift (ξ : ℝ → ℝ) (δ h : ℝ) (α : ℕ → ℝ → ℝ) (n : ℕ) (c : ℝ) :=
  (n:ℝ) * (n*bulk ξ δ h - (2*n - δ*α n c))

namespace Branch

variable {δ h : ℝ} {α : ℕ → ℝ → ℝ} (hb : Branch ξ K R h α) (g : CriticalKernel ξ K R m)

include hb g

/-- Scaled error uniform on the closed twist interval. The result applies
to fixed twists as well as twists approaching either endpoint. -/
theorem twist (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, |c| ≤ 1/2 →
      |shift ξ δ h α n c - 2*velocity δ h*twistTerm m c| ≤ ε := by
  let A := |2*velocity δ h|
  have ha : 0 ≤ A := abs_nonneg _
  have hp : 0 < A+1 := by positivity
  filter_upwards [hb,g.uniform (div_pos hε hp)] with n hn hn'
  let E (c : ℝ) := |shift ξ δ h α n c - 2*velocity δ h*twistTerm m c|
  have ht := hn.1
  have he : ContinuousOn E (Set.Icc (-(1/2)) (1/2)) := by
    unfold E shift twistTerm
    fun_prop
  intro c hc
  have hx : c ∈ closure (Set.Ioo (-(1/2:ℝ)) (1/2)) := by
    rw [closure_Ioo (by norm_num : -(1/2:ℝ) ≠ 1/2)]
    exact abs_le.mp hc
  refine ContinuousWithinAt.closure_le hx ((he c (abs_le.mp hc)).mono Set.Ioo_subset_Icc_self)
    (continuousWithinAt_const (b := ε)) ?_
  intro d hd
  obtain ⟨u,z,hz,hα⟩ := hn.2 d (abs_lt.mpr hd)
  have heq : shift ξ δ h α n d - 2*velocity δ h*twistTerm m d =
      2*velocity δ h*(bareTerm ξ u - twistTerm m d) := by
    unfold shift velocity bulk bareTerm
    rw [hα];ring
  unfold E
  rw [heq,abs_mul]
  exact (mul_le_mul (le_add_of_nonneg_right (zero_le_one' ℝ))
    (hn' d (abs_lt.mpr hd).le u z hz) (abs_nonneg _) hp.le).trans_eq
      (mul_div_cancel₀ _ hp.ne')

end Branch

end Quench.Bethe
end
