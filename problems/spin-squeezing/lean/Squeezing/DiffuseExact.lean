module

public import Squeezing.DiffusePreparation

@[expose] public section

/-!
# An exact thermal correspondence in the controlled dynamical interval
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}
open Layer.Thermal
open Velocity.Pointer hiding slope
variable {u v x b : ℝ} {T : Mat N}
variable {B m a : ℝ}
open HybridGibbs

variable {t γ : ℕ → ℝ}

def experiment (T : Mat N) (J Jz β t : ℝ) :=
  output (xxz 0 J Jz T) (prepare T J Jz β) t

theorem preparation_iff (g : Diffuse P c) (hz : 0 ≤ Jz) (hj : Jz < J)
    (hβ : 0 < β) (hγ : Tendsto γ atTop (𝓝 β))
    (ht : ∀ᶠ i in atTop, t i ∈ Set.Icc 0 (sampleTime (P i) J Jz)) :
    Vanishing (fun i => experiment (P i) J Jz (γ i) (t i)) ↔
      Tendsto (fun i => t i * excess J (γ i)) atTop atTop := by
  have hv := preparation g hz hj hβ hγ
  exact exact_window_iff (r:=fun i => prepare (P i) J Jz (γ i)) g hz hj hβ hγ
    (hv.mono fun _ hi => hi.2.2.1) (hv.mono fun _ hi => hi.1.le)
    (hv.mono fun _ hi => hi.2.1.le) ht

def attainable (P : ∀ i, Mat (n i)) (J Jz β : ℝ) :=
  ∃ t : ℕ → ℝ, (∀ᶠ i in atTop, t i ∈ Set.Icc 0 (sampleTime (P i) J Jz)) ∧
    Vanishing (fun i => experiment (P i) J Jz β (t i))

theorem attainable_iff (g : Diffuse P c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) :
    attainable P J Jz β ↔ 4 < β*J := by
  constructor
  · rintro ⟨t,ht,hh⟩
    have hx := (preparation_iff g hz hj hβ tendsto_const_nhds ht).mp hh
    by_contra! hh'
    obtain ⟨i,hi⟩ := (hx.eventually (eventually_gt_atTop 0)).exists
    rw [excess,max_eq_left (by linarith only [hh'] : β*J/2-2 ≤ 0),mul_zero] at hi
    exact hi.false
  intro hh
  have ht : Tendsto (fun i => sampleTime (P i) J Jz) atTop atTop :=
    duration_top g 2 (by positivity : 0 ≤ 2*|J|) (abs_nonneg (J-Jz))
  have ha : ∀ᶠ i in atTop, sampleTime (P i) J Jz ∈ Set.Icc 0 (sampleTime (P i) J Jz) :=
    (ht.eventually (eventually_ge_atTop 0)).mono fun _ h => ⟨h,le_rfl⟩
  have hp : 0 < excess J β := lt_max_of_lt_right (by linarith only [hh])
  exact ⟨_,ha,(preparation_iff g hz hj hβ tendsto_const_nhds ha).mpr
    (ht.atTop_mul_pos hp tendsto_const_nhds)⟩

theorem exact_correspondence {f : Conjecture.Family} {T S : ∀ i, Mat (f.sites i)}
    {C M : ℕ → ℝ} (g : WeakGap T S C M)
    (hH : ∀ i, f.H i = xxz 0 J Jz (T i)) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) :
    ordered f β ↔ attainable T J Jz β :=
  (g.ordered_iff hH hβ hz hj).trans (attainable_iff g.diffuse hz hj hβ).symm

open GraphEnergy.Torus

theorem powers_exact {d : ℕ} {α : ℝ} (hd : 0 < d) (ha : 0 ≤ α) (hb : α ≤ d)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) :
    ordered (series hd α J Jz) β ↔
      attainable (n:=fun i => extra d i+2) (fun i => profile (label hd i) α) J Jz β := by
  obtain ⟨_,_,_,g⟩ := weak_gap (label hd) (extra_top hd) hd ha hb
  exact exact_correspondence (f:=series hd α J Jz) (T:=fun i => profile (label hd i) α)
    g (J:=J) (Jz:=Jz) (fun _ => rfl) hβ hz hj

end Squeezing.DiffuseSpin
