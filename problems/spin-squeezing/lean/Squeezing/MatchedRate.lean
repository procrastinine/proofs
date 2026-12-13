module

public import Squeezing.ProfileRate
public import Squeezing.SoftExample

@[expose] public section

/-!
# Matched ordered spin systems with different dynamical behavior

The thermal hypotheses are the same for the two constructions. The
coefficient of the quadratic charge is one in the first model and zero
on the fully polarized sector of the second.
-/

noncomputable section
namespace Squeezing.QuarticThermal
open ChainOperators Conjecture GuardHilbert Filter EnergyScale HybridGibbs
open scoped Topology

def cells_band {b : ℝ} (hb : 0 ≤ b) : BandFamily (cells b) where
  K k := base (Dimers.left (k+4)) (Dimers.right (k+4)) (Dimers.weight (k+4))
  F k := potential ((cells b).sites k) b
  b _ := b
  M := 1
  invariant _ := base_rotational _ _ _
  increments := Eventually.of_forall fun _ => AxialBand.quartic _ hb
  hamiltonian _ := by simp only [cells,magnet]; rfl

theorem cells_rate {b : ℝ} (hb : 0 < b) : cubicReadout (cells b) :=
  (cells_band hb.le).cubic hb (Eventually.of_forall fun _ => le_rfl)

/-- Positive curvature, exact fixed temperature and the polarized
power law in the same sequence of qubit Hamiltonians. -/
theorem matched_rate :
    ∃ β ∈ Set.Icc (1/68:ℝ) 64, ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ),
      Tendsto s atTop (𝓝 1) ∧ (∀ k, 0 < s k) ∧
      let f := rescale (cells 1) φ hφ s
      chargeInvariant f ∧ exactMatch f β ∧ ordered f β ∧ linearCharge f β 35 ∧
      cubicReadout f ∧ scalableQuench f β := by
  let a := cells 1
  have hn (k : ℕ) : 0 < a.sites k := by change 0 < 64*(k+4); omega
  have h (k : ℕ) :
      ∃ β ∈ Set.Icc (1/68:ℝ) 64, gibbs (a.H k) (a.H k) β =
        expval (a.H k) (plusX (a.sites k)) ∧
      (1/8:ℝ)*(a.sites k:ℝ)^2 ≤ gibbs (a.H k) (planar (a.sites k)) β ∧
      gibbs (a.H k) ((jz (a.sites k))^2) β ≤ 35*(a.sites k:ℝ) := by
    obtain ⟨β,hβ,he,hp,_,hq⟩ := dimer_match (k+4) (by omega) (b:=1) zero_le_one le_rfl
    rw [show Polarized.hot (1/32) = 1/68 by norm_num [Polarized.hot]] at hβ
    refine ⟨β,hβ,he,by rw [one_div,inv_mul_eq_div]; exact hp,?_⟩
    apply (hq zero_lt_one).trans
    have hs : 1 ≤ (a.sites k:ℝ) := by exact_mod_cast hn k
    have hb : (a.sites k:ℝ)/(2*(β*1)) ≤ (a.sites k:ℝ)/(2*(1/68)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith [hβ.1])
    change (a.sites k:ℝ)/(2*(β*1))+1/4 ≤ 35*(a.sites k:ℝ)
    have hh : (a.sites k:ℝ)/(2*(1/68)) = 34*(a.sites k:ℝ) := by ring
    linarith only [hs,hb,hh]
  obtain ⟨β,hβ,φ,hφ,s,hs,hp,hz,he,ho,hq⟩ := linear_match a
    (by norm_num : (0:ℝ)<1/68) (by norm_num : (0:ℝ)<1/8)
    (by norm_num : (0:ℝ)≤35) (cells_charge 1) hn h
  have hd := (cells_rate zero_lt_one).rescale φ hφ s hs
  exact ⟨β,hβ,φ,hφ,s,hs,hp,hz,he,ho,hq,hd,hd.scalable he⟩

end Squeezing.QuarticThermal
