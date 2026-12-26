import Kpz.YangianCorrected.ReadDrift

/-!
# Estimating register commutators from a physical measurement

For a measurement which sees both signs we use the original rotor.
Otherwise the enlarged rotor gives the same estimate with a fixed
factor, independent of register dimension.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Strings
attribute [local instance 100] LieRing.ofAssociativeRing

namespace StringAtlas
open Probe
variable {ω₁ ω₂ : Type} [Fintype ω₁] [DecidableEq ω₁] [Nonempty ω₁] [Fintype ω₂] [DecidableEq ω₂] [Nonempty ω₂]
  {S₁ J₁ : Triple (Mat ω₁)} {S₂ J₂ : Triple (Mat ω₂)} {J₀ : Triple (Mat (ω₁ × ω₂))}

namespace Frame
variable {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀}
  {K : ℝ} {h : ℕ} {C : ℝ} (x : Frame W₁ W₂ W K h C)

open scoped Classical
variable (p : Sensor S₁ S₂) (F : Mat x.α)

def movement : ℝ :=
  if Spin.Reads S₂ p.D false then Rotor.drift F (x.G.at' 0) else
    Rotor.drift (Copies.double (x.probe F)).F ((Copies.double (x.probe F)).G.at' 0)

def cost : ℝ := x.movement p F+x.δ^h*normalizedHS F

theorem cost_nonneg : 0 ≤ x.cost p F := by
  refine add_nonneg ?_ (mul_nonneg (pow_nonneg x.pos.le _) (normalizedHS_nonneg _))
  rw [movement]
  split <;> exact Rotor.drift_nonneg _ _

theorem double_cost (hp : ¬ Spin.Reads S₂ p.D false) :
    (Copies.double (x.probe F)).load ≤ 3*x.cost p F := by
  rw [cost,movement,ite_eq_right hp]
  let y := Copies.double (x.probe F)
  have hm := Rotor.drift_nonneg y.F (y.G.at' 0)
  have hs : normalizedHS y.F ≤ 3*normalizedHS F := Copies.double_size (x.probe F)
  change Rotor.drift y.F (y.G.at' 0)+x.δ^h*normalizedHS y.F ≤
    3*(Rotor.drift y.F (y.G.at' 0)+x.δ^h*normalizedHS F)
  linarith [mul_le_mul_of_nonneg_left hs (pow_nonneg x.pos.le h)]

def turned (i : p.ι) := x.Rᴴ*siteHom x.α ω₂ (p.D i)*x.R

theorem turned_norm (i : p.ι) : ‖x.turned p i‖ ≤ ‖p.D i‖ := by
  have hr := Rotor.norm_of_unit x.unitary₂.2
  have hs : ‖x.Rᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hr
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hr).trans
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hs).trans (norm_siteHom _ _))))

def measured : ℝ := ∑ i, normalizedHS ⁅x.turned p i,auxHom x.α ω₂ F⁆

theorem measured_nonneg : 0 ≤ x.measured p F := sum_nonneg fun i _ => normalizedHS_nonneg _

theorem le_measured (i : p.ι) : normalizedHS ⁅x.turned p i,auxHom x.α ω₂ F⁆ ≤ x.measured p F :=
  single_le_sum (f:=fun i => normalizedHS ⁅x.turned p i,auxHom x.α ω₂ F⁆) (fun i _ => normalizedHS_nonneg _) (mem_univ i)

variable (W₁ W₂ W K h C)
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

theorem sensor_drift (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : Frame W₁ W₂ W K h C) (F : Mat x.α),
      x.movement p F ≤ c*x.measured p F+c*Real.sqrt x.δ*x.cost p F := by
  let I := Σ x : Frame W₁ W₂ W K h C, Mat x.α
  let P : I → Probe K h := fun t => t.1.probe t.2
  let N : I → ℝ := fun t => t.1.measured p t.2
  have hn (t : I) : 0 ≤ N t := t.1.measured_nonneg p t.2
  by_cases hp : Spin.Reads S₂ p.D false
  · let r := Reading.ordinary P N hn
    have hh := r.window (W:=W₂) (U:=fun t => t.1.R) (X:=fun t => t.1.turned p) hC hK hp
      (fun t => t.1.second) (fun t => t.1.unitary₂) (fun _ _ _ _ => rfl)
      (fun t => t.1.turned_norm p) (fun t => t.1.le_measured p t.2)
    obtain ⟨c,hc,he⟩ := Reading.ordinary_drift P N hn hK hh
    refine ⟨c,hc,fun y A => ?_⟩
    rw [cost,movement,ite_eq_left (@hp),mul_assoc c (Real.sqrt _),← mul_add]
    exact he ⟨y,A⟩
  · obtain ⟨m,n,h₁,h₂,hr⟩ := p.detects.resolve_left hp
    let r := Reading.doubled P N hn
    let U : ∀ t, PairM (Copies.double (P t)).α ω₂ := fun t => mark t.1.R n
    have hu (t : I) : W₂.Follows (Copies.double (P t)).G C (C*((P t).δ*(P t).δ^h)) (U t) :=
      (t.1.doubled h₁ h₂ hC).second
    have hm (t : I) (i : p.ι) (a b : ω₂) :
        blocks ((U t)ᴴ*siteHom (Copies.double (P t)).α ω₂ (p.D i)*U t) a b =
          r.extend t (blocks (t.1.turned p i) a b) := by
      change blocks ((mark t.1.R n)ᴴ*siteHom (t.1.α × Fin 2) ω₂ (p.D i)*mark t.1.R n) a b = _
      rw [mark_turn,mark_zero]
      rfl
    have hh := r.window (W:=W₂) (U:=U) (X:=fun t => t.1.turned p) hC hK hr hu
      (fun t => mark_unit n t.1.unitary₂) hm (fun t => t.1.turned_norm p) (fun t => t.1.le_measured p t.2)
    obtain ⟨c,hc,he⟩ := Reading.doubled_drift P N hn hK hh
    refine ⟨3*c,by positivity,fun y A => ?_⟩
    rw [movement,ite_eq_right hp]
    refine (he ⟨y,A⟩).trans ?_
    change c*(y.measured p A+Real.sqrt y.δ*(Copies.double (y.probe A)).load) ≤ _
    have hl := mul_le_mul_of_nonneg_left (y.double_cost p A hp) (mul_nonneg hc (Real.sqrt_nonneg y.δ))
    nlinarith [mul_nonneg hc (y.measured_nonneg p A)]

end Frame
end StringAtlas
end Kpz.Yangian.Corrected
