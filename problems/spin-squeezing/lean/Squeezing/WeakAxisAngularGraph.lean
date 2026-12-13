module

public import Squeezing.WeakAxisAngularScale
public import Squeezing.WeakAxisPairsMomentQuench
public import Squeezing.WeakAxisPairsShellGraph
public import Squeezing.GraphCostReflection

@[expose] public section

/-!
# Conditions on the exchange and axial bonds
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

namespace Angular
open Pairs GraphSpin GraphSpin.Angle GraphEnergy.Sharp
open GibbsSymmetry (mul_scalar scalar_mul)
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_star C_idem C_charge P_star P_C Ladders ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable {W : Mat N} {i j k l r : ℕ} {H T K : Op N} {q : ℝ}


open GraphDynamics
open Velocity (translate)
open GraphCost (ideal ideal_symmetric ideal_charge)
open ProductEnergy (raising)
open Pairs.Filter (up down up_bound down_bound)
open Parity (allX)
local notation "D₁" => GraphDynamics.shifted N 1
local notation "V₀" => component Z W
local notation "Q₀" => jz N
variable {m d ρ γ : ℝ} {s : Ladders N} {U L : Op N}

/-- All bounds in this definition concern the Hamiltonian alone. The
axial matrix uses ordered pairs, hence half of a bond's coefficient. -/
structure Graph (K : Op N) (W : Mat N) (γ d : ℝ) : Prop where
  symmetric : star K = K
  rotation : Rotational K
  aligned : K (plusX N) = 0
  regular : Regular W
  interchange : W.IsSymm
  row : 0 < γ
  normalized : γ ≤ 1
  defect : 1 + rowDefect W γ ≤ d
  path : ∃ (r : ℕ) (π : Fin (r+1) ≃ Fin N), ∀ v,
    expval (links π) v + absoluteEnergy W v ≤ d*expval K v

variable (G : Graph K W γ d)
variable (p : Scale N m g d ρ)
variable (hgen : H = K + (g:ℂ) • component Z W)

namespace Graph
include G

theorem constant : 1 ≤ d :=
  (le_add_of_nonneg_right (defect_nn W γ)).trans G.defect

theorem abs_row : |γ| ≤ 1 := by rw [abs_of_pos G.row]; exact G.normalized

theorem amp (hn : 0 < N) : amplitude (centered W γ) ≤ 2*d := by
  linarith only [centered_amplitude hn W G.abs_row,G.constant,G.defect]

include hgen

theorem hermitian : H.toLinearMap.IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star H = H
  rw [hgen,star_add K ((g:ℂ) • V₀),star_smul _ V₀,G.symmetric,component_star z_axis,
    Complex.star_def,Complex.conj_ofReal]

theorem charge : Commute H Q₀ := by
  rw [hgen]
  exact G.rotation.z.add_left (HybridQuench.commute_scalar (axial_charge W).symm _)

theorem reflection (v : Space N) : allX N (H v) = H (allX N v) := by
  have hz : ∀ b c, Z (!b) (!c) = (-1:ℂ)*Z b c := by
    intro b c; cases b <;> cases c <;> simp [Z,sign]
  simp only [hgen,add_apply,smul_apply,map_add,map_smul,GraphCost.rotational_reflection G.rotation,
    GraphCost.component_reflection hz (by norm_num)]

theorem mean : expval H (plusX N) = 0 := Shell.energy_plus G.regular G.aligned hgen

include p

theorem low_spectrum {ι : Type*} [Fintype ι] {B : OrthonormalBasis ι ℂ (Space N)}
    {E : ι → ℝ} (he : ∀ i, H (B i) = (E i:ℂ) • B i) :
    let x := Shell.below B E (limit m) (plusX N)
    ‖H x‖ ≤ width m d ρ ∧ N*‖plusX N-x‖ ≤ allowance d ρ*m^15 := by
  obtain ⟨_,π,hc⟩ := G.path
  have ha := (p.shell G.defect (defect_nn W γ)).2.1
  have := p.coupling
  have := defect_nn W γ
  have hh := (Shell.graph π G.regular G.row.le G.normalized p.coupling p.graph p.small_coupling
    hc G.aligned hgen he p.hp p.long ((le_add_of_nonneg_right (by positivity)).trans ha)).trans
      p.shell_width
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (by positivity)).trans hh) p.width_pos.le,
    p.tail ((le_add_of_nonneg_left (by positivity)).trans hh)⟩

theorem projected {ι : Type*} [Fintype ι] {B : OrthonormalBasis ι ℂ (Space N)}
    {E : ι → ℝ} (he : ∀ i, H (B i) = (E i:ℂ) • B i) (hu : preserves H U)
    (hv : v = U (Shell.below B E (limit m) (plusX N))) :
    expval D₁ v ≤ 2*allowance d ρ*m^2 ∧
    ‖D₁ v‖ ≤ 10*radius m d ρ ∧
    expval K (D₁ v) ≤ 720*limit m*(radius m d ρ)^2 ∧
    expval D₁ (D₁ v) ≤ 820*(8*(N:ℝ)^2*d)*limit m*(radius m d ρ)^2 := by
  obtain ⟨_,π,hc⟩ := G.path
  have hdata := Pairs.Moment.graph π G.regular G.row.le G.normalized p.coupling p.dpos
    p.small_coupling hc G.rotation hgen
  obtain ⟨hr,hs,hd⟩ := p.shell G.defect (defect_nn W γ)
  obtain ⟨_,h₁,h₂,_,h₃,h₄⟩ :=
    hdata.projected he (G.charge hgen) (G.mean hgen) hu.1 hu.2.1 hu.2.2 hv
      (G.low_spectrum p hgen he).1 p.radius_one (p.energy_radius G.defect)
      p.width_radius p.hp.le hr hs hd
  exact ⟨h₁.trans (p.first_moment G.defect (defect_nn W γ)),h₂,h₃,h₄⟩

end Graph

end Angular
end Squeezing.WeakAxis
