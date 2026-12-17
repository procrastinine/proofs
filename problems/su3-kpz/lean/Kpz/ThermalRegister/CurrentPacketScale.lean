import Kpz.ThermalRegister.CurrentPacketMark
import Kpz.ThermalCurrent.CurrentFactor
import Kpz.ThermalRegister.CurrentSource
import Kpz.ThermalRegister.CurrentExponential

/-!
# From the stationary suffix sum to the packet bound

At fixed rapidity ratio the normalized susceptibility and
the exponential moment of the marked length are independent
of the register. Only these quantities and the local spin and
renewal constants occur in the packet estimate.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀}
    {Q ρ : Mat α} {L : Law} {z : ℂ}

open Kpz.ThermalTransport
open scoped InnerProductSpace
open Endpoint

namespace SpinPacket

variable [Nonempty α] {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {R : Gate α d} {χ a M : ℝ} {φ : X →L[ℂ] Mat α} {Y : ℕ → X}
    (hχ : 0 < χ) (hp : ∀ x, normalizedHS (φ x) ≤ M * ‖x‖)
    (hg : ∀ n : ℕ, (1+rate R)^n ≤ Real.exp (n*a))
    (hs : Summable (fun m => L.mark m * Real.exp (Mark.width m * a)))


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Kpz.ThermalTransport.Equilibrium H} {b : H} {Λ r D K : ℝ}

def packetBound (L : Law) (a Λ χ D K : ℝ) := 1 +
  Real.sqrt (4*χ⁻¹*D^2*(L.widthMoment 1 + 4*exponentialCost L a*K*Λ^2*L.c⁻¹))

lemma packetBound_pos (L : Law) (a Λ χ D K : ℝ) : 0 < packetBound L a Λ χ D K := by
  unfold packetBound
  positivity

include hp hg hs hχ in
theorem uniform (hm : 0 ≤ M) (hy : Summable (fun n => ‖Y n‖))
    (hφ : ∀ n, φ (Y n) = suffix η β R Q n) (hρ : ‖ρ‖ ≤ 2) (hr : 1 ≤ r)
    (hQ : ‖Q‖ ≤ r*D) (hK : 0 ≤ K)
    (hy' : M*(∑' n, ‖Y n‖) ≤ 4*K*(Λ*r)^2*(L.c⁻¹*‖Q‖))
    (hb : ∀ j : ℤ, 0 ≤ j → (χ:ℂ) * ⟪b,E.T j b⟫_ℂ = pairSeries η β L R Q ρ .spin j)
    (k : ℝ) (W : ℕ) : ‖E.packet k W b‖ ≤ packetBound L a Λ χ D K * r^2 := by
  apply le_of_sq_le_sq _ (mul_nonneg (packetBound_pos ..).le (sq_nonneg _))
  refine (packet_sq hχ hp hg hs hm hy hφ hb k W).trans
    ((packet_scale (norm_nonneg _) (norm_nonneg _) hχ (moment_nonneg L 1)
      (exponentialCost_nonneg L a) hK (inv_nonneg.mpr L.cpos.le) hr hρ hQ hy').trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (((le_max_left _ _).trans_eq Real.sq_sqrt'.symm).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_add_of_nonneg_left zero_le_one) 2)) (sq_nonneg _)

omit [NeZero d] [Nonempty α] in
lemma grow (ha : rate R ≤ a) (n : ℕ) : (1+rate R)^n ≤ Real.exp (n*a) := by
  rw [Real.exp_nat_mul]
  have hr := rate_nonneg R
  exact pow_le_pow_left₀ (by positivity) ((add_le_add le_rfl ha).trans
    (by rw [add_comm]; exact Real.add_one_le_exp _)) _

end SpinPacket

open SpinPacket

theorem packet_exists {χ : ℝ} {d₀ : ℕ} [NeZero d₀] {V : Rep G (Fin d₀)}
    (hN : 0 < N) (hv : 0 < V.cT) (C : ℝ) (v : Fin N → ℝ)
    (β : ℝ) (S : Scale (Z η β)) (hχ : 0 < χ) :
    ∀ᶠ Λ : ℝ in atTop, ∃ B : ℝ, 0 < B ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {s : ℕ}
      (P : Quadratic V α s h₀), 1 ≤ s → Rapid V s h₀ (Λ*s) →
      ∀ F : P.Register d (Λ*s), rate F.R ≤ C * ((s:ℝ)/(Λ*s)) →
      ∀ ρ : Mat α, F.Equilibrium η β (law η β S) ρ →
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (E : Kpz.ThermalTransport.Equilibrium H) (b : H),
      (∀ j : ℤ, 0 ≤ j → (χ:ℂ) * ⟪b,E.T j b⟫_ℂ =
        pairSeries η β (law η β S) F.R (generator P v) ρ .spin j) →
      ∀ k W, ‖E.packet k W b‖ ≤ B * (s:ℝ)^2 := by
  let L := law η β S
  obtain ⟨a,ha,hs⟩ := exponential_moments L
  have ht : Summable (fun m => L.mark m * Real.exp (Mark.width m * a)) := by
    simpa using hs a le_rfl 0
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (C / a)] with Λ hΛ hΛ'
  refine ⟨_,packetBound_pos L a Λ χ (spinCost V h₀ v) (Quadratic.cost V L),?_⟩
  intro α _ _ _ s P hd hr F hF ρ hρ H _ _ _ E b hb k W
  have hp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hs₀ : 0 < (s:ℝ) := by positivity
  have hA : C * ((s:ℝ)/(Λ*s)) ≤ a := by
    rw [show C * ((s:ℝ)/(Λ*s)) = C / Λ by field_simp]
    exact (div_le_iff₀ hp).mpr ((div_le_iff₀ ha).mp hΛ' |>.trans_eq (mul_comm _ _))
  have hg := grow (hF.trans hA)
  let φ := hρ.read.toContinuousLinearMap
  let D := Real.sqrt (Fintype.card α)
  have hD : 0 < D := by unfold D; positivity
  have hφ (x : P.Space ρ) : normalizedHS (φ x) ≤ 2/D * ‖x‖ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (read_hs hρ x) hD.le
  have hy := lifted_suffix_bound (generator_mem P v) hρ hN hv hr
  have hb' : ‖ρ‖ ≤ 2 := norm_of_upper hρ.bounds.nonnegative (by norm_num) hρ.bounds.upper
  refine SpinPacket.uniform hχ hφ hg ht (by positivity) hy.1 (read_output (generator_mem P v) hρ)
    hb' (by exact_mod_cast hd) (generator_norm hv P hd v)
    (Quadratic.cost_pos hv L).le ?_ hb k W
  refine (mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ 2/D)).trans_eq ?_
  unfold D L
  field_simp
  ring

end Kpz.ThermalRegister.Response
