import Kpz.ThermalDefect.Pencil

/-!
# A common disk of convergence for all register dimensions
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


/-- The index is an entire sequence of numerators. Its realization by
a register is needed for estimates, but the set itself has no bound
on the register dimension. -/
abbrev Numerator := ℕ → ℂ → ℂ

variable (η θ : Bond d)

def entry (X Y : Term α d) : Numerator :=
  fun n z => numerator η θ (fun _ => X) (fun _ => Y) n z 0

def inputs : Set Numerator := {i | ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β)
    (_ : Nonempty β) (X Y : Term β d), ‖X‖ + ‖Y‖ ≤ 1 ∧ i = entry η θ X Y}

lemma entry_mem {X Y : Term α d} (h : ‖X‖ + ‖Y‖ ≤ 1) :
    entry η θ X Y ∈ inputs η θ := ⟨α,inferInstance,inferInstance,inferInstance,X,Y,h,rfl⟩

def evaluate (n : ℕ) (z : ℂ) (i : Numerator) := i n z

def finite (n : ℕ) (p : ℂ × Numerator) :=
  quotients evaluate (openPartition η θ) n p

lemma uniform_control : Controlled (inputs η θ) evaluate := by
  refine ⟨Real.exp (‖η.h‖ + ‖η.h‖ + ‖θ.h‖ + 1),Real.one_le_exp (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn i hi
  obtain ⟨α,ha,hb,hc,X,Y,he,rfl⟩ := hi
  exact controlled_bound η θ (fun _ => X) (fun _ => Y) (w:=0) zero_le_one he hn

lemma finite_real (X Y : Term α d) (n : ℕ) (t : ℝ) :
    finite η θ n (t,entry η θ X Y) = single (affineBond η θ t) 1 (X + (t:ℂ) • Y) n :=
  quotients_real η θ (fun _ => X) (fun _ => Y) n t 0

theorem uniform_convergence :
    ∃ r : ℝ, 0 < r ∧ (∀ᶠ n in atTop, ∀ z ∈ ball (0:ℂ) r, openPartition η θ n z ≠ 0) ∧
      ∃ g, TendstoUniformlyOn (finite η θ) g atTop (ball (0:ℂ) r ×ˢ inputs η θ) := by
  let K := ‖η.h‖ + ‖θ.h‖ + 1
  obtain ⟨C,q,hc,hq,hr,hg⟩ := uniform_steps K 1 (by unfold K;positivity)
  apply (uniform_control η θ).uniform (openPartition_normalized η θ)
    (openPartition_regular η θ) hq hr hc
  filter_upwards [eventually_ge_atTop 2] with n hn x hx i hi
  obtain ⟨α,ha,hb,hc,X,Y,he,rfl⟩ := hi
  change ‖finite η θ (n+1) _ - finite η θ n _‖ ≤ _
  rw [finite_real,finite_real]
  apply hg n hn
  · exact (affineBond_cost η θ hx).trans (le_add_of_nonneg_right zero_le_one)
  · refine (norm_add_le _ _).trans ((add_le_add le_rfl ?_).trans (he.trans ?_))
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    · exact le_add_of_nonneg_left (by positivity)

end Kpz.ThermalPressure
