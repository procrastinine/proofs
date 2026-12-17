import Kpz.ThermalPressure.Uniform

/-!
# A common bound for limiting boundary perturbations
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


variable (η θ : Bond d)

def extended (p : ℂ × Numerator) := limUnder atTop (fun n => finite η θ n p)

def gauge (z : ℂ) (X Y : Term α d) := extended η θ (z,entry η θ X Y)

lemma gauge_real (t : ℝ) (X Y : Term α d) :
    gauge η θ t X Y = limit (affineBond η θ t) 1 (X + (t:ℂ) • Y) := by
  unfold gauge extended limit
  simp only [finite_real]

structure Disk (r C : ℝ) : Prop where
  radius : 0 < r
  cost : 1 ≤ C
  free : ∀ᶠ n in atTop, ∀ z ∈ ball (0:ℂ) r, openPartition η θ n z ≠ 0
  uniform : TendstoUniformlyOn (finite η θ) (extended η θ) atTop (ball (0:ℂ) r ×ˢ inputs η θ)
  bound : ∀ z ∈ ball (0:ℂ) r, ∀ i ∈ inputs η θ, ‖extended η θ (z,i)‖ ≤ C

theorem common_disk : ∃ r C, Disk η θ r C := by
  obtain ⟨s,hs,hp,g,hg⟩ := uniform_convergence η θ
  obtain ⟨t,ht,hl⟩ := openPartition_regular η θ (1/2) (by norm_num) (by norm_num)
  let r := min s (min t 1)
  have hr : 0 < r := lt_min hs (lt_min ht one_pos)
  have hr₀ : ball (0:ℂ) r ⊆ ball (0:ℂ) s := ball_subset_ball (min_le_left _ _)
  have h : TendstoUniformlyOn (finite η θ) (extended η θ) atTop
      (ball (0:ℂ) r ×ˢ inputs η θ) := by
    refine (hg.congr_right ?_).mono (Set.prod_mono hr₀ Set.Subset.rfl)
    exact fun _ hx => (hg.tendsto_at hx).limUnder_eq.symm
  obtain ⟨A,hA,he⟩ := uniform_control η θ
  obtain ⟨n,hn,h₁,h₂⟩ :=
    (hl.and (he.and (Metric.tendstoUniformlyOn_iff.mp h 1 one_pos))).exists
  have ha : 0 < A := zero_lt_one.trans_le hA
  refine ⟨r,1+A^n/(1/2)^n,hr,le_add_of_nonneg_right (by positivity),
    hp.mono (fun j hj z hz => hj z (hr₀ hz)),h,?_⟩
  intro z hz i hi
  have hm := (lt_min_iff.mp (mem_ball_zero_iff.mp hz)).2
  obtain ⟨hz₀,hz₁⟩ := lt_min_iff.mp hm
  have ht := h₂ (z,i) ⟨hz,hi⟩
  rw [dist_eq_norm] at ht
  refine (norm_le_norm_sub_add _ (finite η θ n (z,i))).trans (add_le_add ht.le ?_)
  rw [finite,quotients,norm_div]
  exact div_le_div₀ (by positivity) ((h₁ i hi).2 z hz₁.le) (by positivity) (hn z hz₀)

namespace Disk

variable {η θ} {r C : ℝ} (h : Disk η θ r C)
include h

lemma bounded {z : ℂ} (hz : z ∈ ball (0:ℂ) r)
    {X Y : Term α d} (hx : ‖X‖ + ‖Y‖ ≤ 1) : ‖gauge η θ z X Y‖ ≤ C :=
  h.bound _ hz _ (entry_mem η θ hx)

lemma finite_bound :
    ∀ᶠ n in atTop, ∀ z ∈ ball (0:ℂ) r, ∀ i ∈ inputs η θ, ‖finite η θ n (z,i)‖ ≤ C+1 := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.uniform 1 one_pos] with n hn z hz i hi
  have ht := hn (z,i) ⟨hz,hi⟩
  rw [dist_comm,dist_eq_norm] at ht
  rw [add_comm]
  exact (norm_le_norm_sub_add _ (extended η θ (z,i))).trans (add_le_add ht.le (h.bound z hz i hi))

end Disk

end Kpz.ThermalPressure
