import Kpz.Ballistic.Motion

/-!
# Persistence of the current overlap at fixed time

The current evolves with the physical Hamiltonian. Move its
generator to the extensive observable using stationarity for the
coupled Hamiltonian. The difference of the two generators is the
action of the incoming boundary term.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalOrder Kpz.Singlet

namespace Jet
variable (J : Jet η R)

lemma extensive_size (hp : J.Symmetry P ψ) (hs : J.Sufficient ψ Q) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, deviation (J.state β P ψ false n) 1 (J.extensive n) ≤
      C * Real.sqrt (n+1:ℕ) := by
  obtain ⟨C,hc,h⟩ := pass_size η β hp.physical.herm (J.field_herm hp.aux β false) false
    (J.C false) (hs hp.physical.herm β).1
  refine ⟨C,hc,fun n => ?_⟩
  have he := h n (n+1) le_rfl
  rw [← pass_partial R _ _ le_rfl] at he
  simpa only [state,extensive,passSum,Fin.isLt,↓reduceIte] using he

lemma drift_change (hp : J.Symmetry P ψ) (β : ℝ) (A : Obs d (n+1)) (s : ℝ) :
    let D := drift (η.HZ 0 (n+1)) A s
    J.currentPair β P ψ n (evo (η.HZ 0 (n+1)) s A) - J.currentPair β P ψ n A =
      -pairing (J.state β P ψ false n) (spinDeriv (J.energy false n) (J.extensive n))
        (siteHom α _ D) - pairing (J.state β P ψ false n) (J.extensive n)
          (endAction (J.C false) n D) := by
  intro D
  have he : siteHom α _ (spinDeriv (η.HZ 0 (n+1)) D) =
      spinDeriv (J.energy false n) (siteHom α _ D) - endAction (J.C false) n D := by
    rw [energy,J.localize,Auxiliary.free,endAction_apply,spinDeriv,spinDeriv,spinDeriv,
      map_smul,map_sub,map_mul,map_mul,Matrix.add_mul,Matrix.mul_add,← smul_sub]
    congr 1
    abel
  rw [← map_sub,← drift_flow]
  change pairing _ _ (siteHom α _ (spinDeriv _ D)) = _
  rw [he,map_sub,paired,connected_deriv (J.stationary hp β false n)]
  rfl

lemma drift_change_bound (hp : J.Symmetry P ψ) (β : ℝ) {A : Obs d (n+1)}
    (ha : Aᴴ = A) (s : ℝ) {Y V : ℝ}
    (hu : deviation (J.state β P ψ false n) 1 (J.extensive n) ≤ V)
    (h₁ : deviation (J.state β P ψ false n) 1
      (siteHom α _ (drift (η.HZ 0 (n+1)) A s)) ≤ Y)
    (h₂ : ‖endAction (J.C false) n (drift (η.HZ 0 (n+1)) A s)‖ ≤ 1) :
    ‖J.currentPair β P ψ n (evo (η.HZ 0 (n+1)) s A) - J.currentPair β P ψ n A‖ ≤
      Y * (‖J.E true‖+‖J.E false‖) + V := by
  have hh := J.state_herm hp β false n
  rw [J.drift_change hp β A s]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg,paired]
    refine (connected_bound hh (by rw [conjTranspose_siteHom,drift_herm
      (η.HZ_conjTranspose _ _) ha]) _).trans ?_
    exact mul_le_mul h₁ ((ThermalOrder.dev_norm hh _).trans (J.rate_bound n))
      (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h₁)
  · rw [paired]
    have hx := deviation_cauchy _ 1 (endAction (J.C false) n
      (drift (η.HZ 0 (n+1)) A s))ᴴ (J.extensive n) hh
    rw [covariance,conjTranspose_conjTranspose] at hx
    refine hx.trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_).trans hu)
    exact (ThermalOrder.dev_norm hh _).trans (by rw [Matrix.l2_opNorm_conjTranspose]; exact h₂)

end Jet


namespace Jet

variable (J : Jet η R)

theorem integrated (hp : J.Symmetry P ψ) (β : ℝ) {A : Obs d (n+1)}
    (ha : Aᴴ = A) {t V Y : ℝ} (ht : 0 ≤ t)
    (hu : deviation (J.state β P ψ false n) 1 (J.extensive n) ≤ V)
    (h₁ : ∀ s : ℝ, 0 ≤ s → s ≤ t → deviation (J.state β P ψ false n) 1
      (siteHom α _ (drift (η.HZ 0 (n+1)) A s)) ≤ Y)
    (h₂ : ∀ s : ℝ, 0 ≤ s → s ≤ t → ‖endAction (J.C false) n (drift (η.HZ 0 (n+1)) A s)‖ ≤ 1) :
    t * ‖J.currentPair β P ψ n A‖ ≤ Y * V + (Y * (‖J.E true‖+‖J.E false‖) + V)*t := by
  let L := J.currentPair β P ψ n
  let H := η.HZ 0 (n+1)
  have hm : ‖L (drift H A t)‖ ≤ Y * V := by
    change ‖connected _ _ (siteHom α _ _) _‖ ≤ _
    refine (connected_bound (J.state_herm hp β false n) (by
      rw [conjTranspose_siteHom,drift_herm (η.HZ_conjTranspose _ _) ha]) _).trans ?_
    exact mul_le_mul (h₁ _ ht le_rfl) hu (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans (h₁ _ ht le_rfl))
  have hd := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (f:=fun s => L (evo H s A) - L A) (C:=Y * (‖J.E true‖+‖J.E false‖) + V) fun s hs => by
      rw [Set.uIoc_of_le ht] at hs
      exact J.drift_change_bound hp β ha s hu (h₁ s hs.1.le hs.2) (h₂ s hs.1.le hs.2)
  have hc : Continuous fun s => L (evo H s A) :=
    (realMap L).continuous.comp (evo_continuous H A)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 t)
    (continuous_const.intervalIntegrable 0 t),intervalIntegral.integral_const,sub_zero,
    abs_of_nonneg ht,← drift_map] at hd
  have he := norm_le_norm_sub_add (t • L A) (L (drift H A t))
  rw [norm_smul,Real.norm_of_nonneg ht,norm_sub_rev] at he
  exact he.trans ((add_le_add hd hm).trans_eq (add_comm _ _))

end Jet

end Kpz.Ballistic
