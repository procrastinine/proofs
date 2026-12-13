module

public import Squeezing.GraphEnergyMeanGapOptimal

@[expose] public section

/-!
# Thermal order and all-time concentration with a vanishing gap

The Gibbs state attains at least the trial pressure. The matching
product has exactly the same trial value before and after every
energy-preserving unitary evolution.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter GraphDynamics Layer.Thermal
open scoped Topology
variable {n : ℕ → ℕ} {P S : ∀ k, Mat (n k)} {c M : ℕ → ℝ}
  {σ : ∀ k, Op (n k)} {u v m β J Jz : ℝ}

namespace WeakGap
variable (g : WeakGap P S c M)
include g

theorem exact_level (h : ∀ᶠ k in atTop, ∃ d : Density (σ k),
    n k*pressure u m ≤ d.entropy + mean (σ k) (coupling (P k) u v)) :
    GapOptimal P c σ u v m := by
  intro ε hε
  filter_upwards [h,g.data] with k hk hg
  obtain ⟨d,hd⟩ := hk
  exact ⟨d,(mul_le_mul_of_nonneg_left (sub_le_self _ (mul_pos hg.positive hε).le)
    (Nat.cast_nonneg _)).trans hd⟩

theorem equilibrium (hm : Phase (β*J/2) m) (Jz : ℝ) :
    GapOptimal P c (fun k => base (xxz 0 J Jz (P k)) β) (β*J/2) (β*Jz/2) m := by
  apply g.exact_level
  filter_upwards [g.data] with k hk
  refine ⟨gibbs_density (ferro_symm _ _ _) β,?_⟩
  rw [←pressure_id]
  exact pressure_lower hk.regular hm Jz

theorem of_level (hm : Phase (β*J/2) m) (hβ : 0 ≤ β)
    (he : ∀ᶠ k in atTop, ∃ d : Density (σ k), n k*spinEntropy (2*m) ≤ d.entropy ∧
      mean (σ k) (xxz 0 J Jz (P k)) ≤ mean (Mixed.state (n k) (2*m) 0) (xxz 0 J Jz (P k))) :
    GapOptimal P c σ (β*J/2) (β*Jz/2) m := by
  apply g.exact_level
  filter_upwards [he,g.data] with k hk hg
  obtain ⟨d,hd,hs⟩ := hk
  refine ⟨d,?_⟩
  rw [product_energy hg.regular] at hs
  rw [←hm.entropy_eq,score_eq,mean_scale]
  linarith only [hd,mul_le_mul_of_nonneg_left hs hβ]

theorem matched {γ : ℕ → ℝ} (hm : Phase (β*J/2) m) (hβ : 0 ≤ β)
    (he : ∀ᶠ k in atTop, gibbs (xxz 0 J Jz (P k)) (xxz 0 J Jz (P k)) (γ k) =
      mean (Mixed.state (n k) (2*m) 0) (xxz 0 J Jz (P k))) :
    GapOptimal P c (fun k => base (xxz 0 J Jz (P k)) (γ k)) (β*J/2) (β*Jz/2) m := by
  apply g.of_level hm hβ
  have hp : |2*m| < 1 := abs_lt.mpr (by constructor <;>
    linarith only [hm.bounds.1,hm.bounds.2])
  filter_upwards [he] with k hk
  refine ⟨gibbs_density (ferro_symm _ _ _) _,?_,?_⟩
  · simpa only [spinEntropy_abs hp] using gibbs_entropy_floor (ferro_symm _ _ _) hp hk
  rw [base_mean (ferro_symm _ _ _),hk]

theorem orbit {U : ∀ k, Op (n k)} (hm : Phase (β*J/2) m) (hβ : 0 ≤ β)
    (hu : ∀ᶠ k in atTop, U k ∈ unitary (Op (n k)))
    (he : ∀ᶠ k in atTop, Commute (U k) (xxz 0 J Jz (P k))) :
    GapOptimal P c (fun k => evolve (U k) (Mixed.state (n k) (2*m) 0)) (β*J/2) (β*Jz/2) m := by
  apply g.of_level hm hβ
  have hp : |2*m| < 1 := abs_lt.mpr (by constructor <;>
    linarith only [hm.bounds.1,hm.bounds.2])
  filter_upwards [hu,he] with k hk hh
  obtain ⟨d,hd⟩ := orbit_entropy hk hp
  rw [spinEntropy_abs hp] at hd
  exact ⟨d,hd.ge,(orbit_energy hk hh _).le⟩

theorem plane (hm : Phase (β*J/2) m) (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) :
    Tendsto (fun k => gibbs (xxz 0 J Jz (P k)) (planar (n k)) β/(n k:ℝ)^2)
      atTop (𝓝 (m^2)) := by
  have hh := (g.equilibrium hm Jz).plane g hm (by positivity)
    (by linarith only [mul_lt_mul_of_pos_left hj hβ])
  exact hh.congr fun k => by rw [base_mean (ferro_symm _ _ _)]

theorem quench_concentration (hm : Phase (β*J/2) m)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : ℝ,
      let ρ := evolve (propagator (xxz 0 J Jz (P k)) t) (Mixed.state (n k) (2*m) 0)
      mean ρ ((radiusError (n k) m)^2)/(n k:ℝ)^4 < ε ∧
      mean ρ (((lossError (n k) m)^2)^2)/(n k:ℝ)^4 < ε := by
  apply eventually_uniform
  intro t
  have h := g.orbit hm hβ.le (Jz:=Jz)
    (U:=fun k => propagator (xxz 0 J Jz (P k)) (t k))
    (Eventually.of_forall fun k => propagator_unitary (ferro_symm _ _ _) _)
    (Eventually.of_forall fun k => propagator_commutes (Commute.refl _) _)
  have hx : β*Jz/2 < β*J/2 := by linarith only [mul_lt_mul_of_pos_left hj hβ]
  exact ((h.radius_concentration g hm (by positivity) hx).eventually_lt_const hε).and
    ((h.loss_concentration g hm (by positivity) hx).eventually_lt_const hε)

end WeakGap

theorem WeakGap.ordered_iff {f : Conjecture.Family} {T B : ∀ k, Mat (f.sites k)}
    (h : WeakGap T B c M) (he : ∀ k, f.H k = xxz 0 J Jz (T k))
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) :
    ordered f β ↔ 4 < β*J := by
  obtain ⟨m,hp⟩ := phase_exists (half_pos (mul_pos hβ (hz.trans_lt hj)))
  have hx := h.plane hp hβ hz hj
  have hq := h.diffuse.axial hp hβ hz hj
  simp_rw [←he] at hx hq
  rw [ordered_of_limits f hp.bounds.1 hx hq,hp.ordered_iff]
  constructor <;> intro <;> linarith

end Squeezing.GraphEnergy.MeanField
