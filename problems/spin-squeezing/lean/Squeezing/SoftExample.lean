module

public import Squeezing.SplitDynamics
public import Squeezing.QuarticThermalSoft

@[expose] public section

/-!
# A four-body counterexample with bounded charge fluctuations per spin

The only interactions besides the collective spin polynomials are
signed exchange on a graph and products of exchange with Q². Neither a
projection onto one representation nor an externally controlled pulse
is needed for the all-time obstruction.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture GuardHilbert HybridGibbs Filter EnergyScale
open scoped Topology

def linearCharge (f : Family) (β C : ℝ) : Prop :=
  ∀ k, gibbs (f.H k) ((jz (f.sites k))^2) β ≤ C*(f.sites k:ℝ)

namespace EnergyScale

theorem linear_match (f : Family) {b B c C : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hC : 0 ≤ C)
    (hz : chargeInvariant f) (hn : ∀ k, 0 < f.sites k)
    (h : ∀ k, ∃ β ∈ Set.Icc b B,
      gibbs (f.H k) (f.H k) β = expval (f.H k) (plusX (f.sites k)) ∧
      c*(f.sites k:ℝ)^2 ≤ gibbs (f.H k) (planar (f.sites k)) β ∧
      gibbs (f.H k) ((jz (f.sites k))^2) β ≤ C*(f.sites k:ℝ)) :
    ∃ β ∈ Set.Icc b B, ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ),
      Tendsto s atTop (𝓝 1) ∧ (∀ k, 0 < s k) ∧
      let g := rescale f φ hφ s
      chargeInvariant g ∧ exactMatch g β ∧ ordered g β ∧ linearCharge g β C := by
  choose β hi he hp hq using h
  have hu (k : ℕ) : gibbs (f.H k) ((jz (f.sites k))^2) (β k) ≤
      C*(f.sites k:ℝ)*Real.sqrt (f.sites k)+0 := by
    rw [add_zero]
    exact (hq k).trans <| le_mul_of_one_le_right (by positivity)
      ((Real.le_sqrt zero_le_one (Nat.cast_nonneg _)).mpr
        (by rw [one_pow]; exact_mod_cast hn k))
  obtain ⟨a,ha,φ,hφ,s,hs,hs',heq,hz',he',ho⟩ :=
    matched_subsequence f β hb hc hi hz he hp hu
  refine ⟨a,ha,φ,hφ,s,hs,hs',hz',he',ho,?_⟩
  intro k
  simp only [rescale,thermal,heq]
  exact hq _

theorem no_window_of_floor (f : Family) {c : ℝ} (hc : 0 < c)
    (h : ∀ k, 10^10 ≤ f.sites k → ∀ t : ℝ,
      ¬ squeezeWitness (Protection.schrodinger (f.H k) t (plusX (f.sites k))) c)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) (T : ℕ → ℝ) :
    ¬ gainWithin (rescale f φ hφ s) T := by
  let g := rescale f φ hφ s
  intro hh
  obtain ⟨k,hn,t,_,hw⟩ := ((g.growing.eventually (eventually_ge_atTop (10^10))).and
    (hh c hc)).exists
  have hw' : squeezeWitness (Protection.schrodinger
      ((s k:ℂ) • f.H (φ k)) t (plusX (f.sites (φ k)))) c := hw
  rw [EnergyScale.evolution] at hw'
  exact h _ hn _ hw'

end EnergyScale
namespace QuarticThermal
variable {N : ℕ} {Edge : Type*} [Fintype Edge]

/-- The constants are uniform in the signed graph. -/
theorem soft_obstruction (hN : 10^10 ≤ N) (l r : Edge → Fin N) (J : Edge → ℝ)
    (hJ : ∀ e, J e ≤ 0) (hneg : Polarized.negativeMass J ≤ N/32)
    (hcut : Polarized.favorable l r J) :
    let H := soft l r J
    Commute H (jz N) ∧
    (∃ β ∈ Set.Icc (1/68:ℝ) 64, gibbs H H β = expval H (plusX N) ∧
      (N:ℝ)^2/8 ≤ gibbs H (planar N) β ∧ gibbs H ((jz N)^2) β ≤ 10^9*(N:ℝ)) ∧
    ∀ t q : ℝ, squeezeWitness (Protection.schrodinger H t (plusX N)) q →
      (1:ℝ)/10^24 < q :=
  ⟨soft_conserved _ _ _,soft_match (by omega) hJ hneg hcut,fun t _ => soft_floor hN l r J t⟩

def softCells : Family where
  sites k := 64*(k+4)
  growing := (cells 0).growing
  H k := soft (Dimers.left (k+4)) (Dimers.right (k+4)) (Dimers.weight (k+4))
  hermitian _ := soft_symmetric _ _ _

/-- All volumes in the selected family have the same temperature,
an exact energy match, and charge variance O(N). -/
theorem soft_counterexample :
    ∃ β ∈ Set.Icc (1/68:ℝ) 64, ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ),
      Tendsto s atTop (𝓝 1) ∧ (∀ k, 0 < s k) ∧
      let f := rescale softCells φ hφ s
      chargeInvariant f ∧ exactMatch f β ∧ ordered f β ∧ linearCharge f β (10^9) ∧
        ∀ T : ℕ → ℝ, ¬ gainWithin f T := by
  have hz : chargeInvariant softCells := fun _ => soft_conserved _ _ _
  have h (k : ℕ) :
      ∃ β ∈ Set.Icc (1/68:ℝ) 64, gibbs (softCells.H k) (softCells.H k) β =
        expval (softCells.H k) (plusX (softCells.sites k)) ∧
      (1/8:ℝ)*(softCells.sites k:ℝ)^2 ≤
        gibbs (softCells.H k) (planar (softCells.sites k)) β ∧
      gibbs (softCells.H k) ((jz (softCells.sites k))^2) β ≤ 10^9*(softCells.sites k:ℝ) := by
    obtain ⟨β,hβ,he,hp,hq⟩ := soft_match (by omega : 256 ≤ 64*(k+4))
      (fun _ => by norm_num [Dimers.weight]) (Dimers.mass (k+4)) (Dimers.favorable (k+4))
    exact ⟨β,hβ,he,by rw [one_div,inv_mul_eq_div]; exact hp,hq⟩
  obtain ⟨β,hβ,φ,hφ,s,hs,hp,hz',he,ho,hq⟩ := linear_match softCells
    (by norm_num : (0:ℝ)<1/68) (by norm_num : (0:ℝ)<1/8)
    (by norm_num : (0:ℝ)≤10^9) hz (fun k => by change 0 < 64*(k+4); omega) h
  refine ⟨β,hβ,φ,hφ,s,hs,hp,hz',he,ho,hq,no_window_of_floor softCells
    (by norm_num : (0:ℝ)<1/10^24) ?_ φ hφ s⟩
  intro k hn t hw
  exact lt_irrefl _ (soft_floor (N:=64*(k+4)) hn (Dimers.left (k+4))
    (Dimers.right (k+4)) (Dimers.weight (k+4)) t hw)

end QuarticThermal
end Squeezing
