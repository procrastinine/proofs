module

public import Squeezing.RadiusObservation
public import Squeezing.RadiusTime
public import Squeezing.RadiusLaw

@[expose] public section

/-!
# An asymptotic squeezing law without any lower bound on the range relative to the side length
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

namespace Cells
open GraphEnergy.Torus (Point step step_neg interval interval_size point_card)
variable {D L s M R n u k : ℕ}


open Filter DiffuseSpin MixedNoise Mixed
open scoped Topology

variable {r x : ℕ → ℕ} {t : ℕ → ℝ} {n : ℕ → ℕ} {P : ∀ i, Mat (n i)}

theorem error_limit (hK : 1 ≤ K) (ht : Tendsto t atTop atTop)
    (hb : Tendsto (fun i => slots D (r i) (x i)) atTop atTop)
    (hw : Tendsto (fun i => t i ^ (D+3) / slots D (r i) (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => error D (r i) (x i) (depth D (slots D (r i) (x i)) K (t i)) K)
      atTop (𝓝 0) := by
  have h1 := (depth_window hb hK ht hw).const_mul (64*K^2*growth K*16^D)
  have h2 := (depth_tail D hb K t).const_mul (4*K)
  have he := ((((h1.const_mul (16^D)).add h2).const_mul (48^D)).add
    (h2.const_mul (32^D*cost D))).const_mul 4
  simp only [mul_zero,add_zero] at he
  refine he.congr fun i => ?_
  simp only [error,bound,bulk,weight,leakage,pow_add,div_eq_mul_inv]
  ring

/-- The number of slots per averaging volume diverges. The total
volume may grow arbitrarily fast. -/
structure Sequence {n : ℕ → ℕ} (P : ∀ i, Mat (n i)) (D : ℕ) (r x : ℕ → ℕ)
    (Δ K : ℝ) : Prop where
  actual : ∀ᶠ i in atTop, System D (r i) (x i) Δ K (P i)
  growing : Tendsto (fun i => slots D (r i) (x i)) atTop atTop

def Window (D : ℕ) (r x : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  Tendsto t atTop atTop ∧
    Tendsto (fun i => t i ^ (D+3)/slots D (r i) (x i)) atTop (𝓝 0)

def tolerance (D : ℕ) (r x : ℕ → ℕ) (t : ℕ → ℝ) (K : ℝ) (i : ℕ) :=
  error D (r i) (x i) (depth D (slots D (r i) (x i)) K (t i)) K

namespace Sequence
variable (h : Sequence P D r x Δ K)
include h

theorem size : Tendsto n atTop atTop :=
  tendsto_atTop_mono' _ (h.actual.mono fun _ hi => hi.size) h.growing

theorem parameters : 1 ≤ K ∧ Δ < 1 := by
  obtain ⟨i,hi⟩ := h.actual.exists
  exact hi.parameters

theorem estimate :
    ∀ᶠ i in atTop, ∀ u ∈ Set.Icc 0 (t i),
      Estimate (output (H (P i) Δ) 1 u) 1 (DiffuseSpin.shear 1 (1-Δ) u)
        (tolerance D r x t K i) := by
  filter_upwards [h.actual,h.growing.eventually (eventually_ge_atTop 2)] with i hi hh u hu
  exact hi.observation (hh.trans hi.size)
    ((root_pos (D:=D) (show 0 < slots D (r i) (x i) by omega)).trans_le (le_max_left _ _))
    ⟨hu.1,hu.2.trans (depth_time _ _ h.parameters.1 _)⟩

theorem vanishes (hw : Window D r x t) :
    Tendsto (tolerance D r x t K) atTop (𝓝 0) :=
  error_limit h.parameters.1 hw.1 h.growing hw.2

theorem tracking (hw : Window D r x t) :
    Tracking (fun i => output (H (P i) Δ) 1 (t i)) (fun _ => 1)
      (fun i => DiffuseSpin.shear 1 (1-Δ) (t i)) (tolerance D r x t K) := by
  refine DiffuseSpin.tracking ?_ (h.vanishes hw) one_pos tendsto_const_nhds
    (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [h.estimate (t:=t),hw.1.eventually (eventually_ge_atTop 0)] with i hi ht
  exact hi _ ⟨ht,le_rfl⟩

theorem retained (hw : Window D r x t) :
    Maintains (fun i => H (P i) Δ) (fun _ => 1) t 1 := by
  intro ε hε
  filter_upwards [h.estimate (t:=t),(h.vanishes hw).eventually_le_const hε] with i hi he u hu
  exact (hi u hu).contrast.trans he

theorem law (hw : Window D r x t) :
    Vanishing (fun i => GraphCost.quench (H (P i) Δ) (t i)) ∧
    Tendsto (fun i => t i ^ 2 * Mixed.cost (GraphCost.quench (H (P i) Δ) (t i)))
      atTop (𝓝 (4/(1-Δ)^2)) := by
  have hr := (h.tracking hw).clock (sub_ne_zero.mpr h.parameters.2.ne')
    (fun i => rfl) one_pos tendsto_const_nhds hw.1
  simpa only [pure_output,one_pow,one_mul] using hr

def family (h : Sequence P D r x Δ K) : Conjecture.Family where
  sites := n
  growing := h.size
  H i := H (P i) Δ
  hermitian _ := H_symm _ _

theorem invariant : chargeInvariant h.family := fun _ => H_charge _ _

theorem polarized (hw : Window D r x t) : polarizedGainWithin h.family t :=
  polarized_of_gain hw.1 (h.retained hw) (h.law hw).1

end Sequence

end Cells
end Squeezing.Radius
