module

public import Squeezing.GraphEnergyGaussianBalancePacketNecessity

@[expose] public section

/-!
# Uniform estimates without an ordered magnetization

A bounded fourth charge moment and a bounded unnormalised thermal
commutator suffice. This formulation allows a time interval whose
length grows with the system size and does not assume long-range
order.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset GibbsSymmetry RotationSpectrum.Radius
namespace Packet
variable {N : ℕ} {w : Magnet N} {β a t R θ C : ℝ}
variable {n : ℕ → ℕ} {W : ∀ i, Magnet (n i)} {b A u : ℕ → ℝ}

variable {B v : ℝ}


theorem short_cauchy (R : ℝ) (T : Op N) :
    shortMass R T ≤ Real.sqrt (hs (short N R * T)^2 * chargeCost T) := by
  let f := fun j => hs (short N R * T * Packet.C N j)
  let g := fun j => normWeight N j * f j
  have hf : ∑ j ∈ range (N+1), f j^2 = hs (short N R*T)^2 := C_HS _
  have hg : ∑ j ∈ range (N+1), g j^2 ≤ chargeCost T := by
    apply sum_le_sum
    intro j _
    have hv : normWeight N j ≤ (2+|coordinate N j|)^2 := by
      rw [normWeight]
      nlinarith only [sq_abs (coordinate N j),abs_nonneg (coordinate N j)]
    have hu : f j^2 ≤ hs (T*Packet.C N j)^2 := by
      unfold f
      rw [mul_assoc]
      exact short_hs _ _
    rw [show g j = normWeight N j * f j from rfl,mul_pow,sq (normWeight N j),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hv hu (sq_nonneg _) (sq_nonneg _))
      (normWeight_pos _ _).le
  have he : shortMass R T = ∑ j ∈ range (N+1), f j*g j := by
    rw [shortMass,sqNorm]
    refine sum_congr rfl fun j _ => ?_
    change normWeight N j * f j^2 = f j*(normWeight N j*f j)
    ring
  rw [he]
  apply Real.le_sqrt_of_sq_le
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hf.le hg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem charge_fourth {f : w.Frame} {T : Op N} (h : Law f β T) (hq : w.Q = jz N) :
    chargeCost T ≤ 20*(1+moment f β 4) := by
  rw [chargeCost]
  have he := h.charge_total hq (fun q => (1+q^2)*(2+|q|)^2)
  simp only [normWeight,←mul_assoc]
  rw [he]
  apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (charge_scalar (charge f i)) (f.prob_pos β i).le).trans_eq
  simp only [mul_left_comm (f.prob β _) (20:ℝ),←mul_sum]
  simp only [mul_add,mul_one,sum_add_distrib,f.prob_sum,moment]

def residualSquare (w : Magnet N) (β a : ℝ) :=
  gibbs w.H (Magnet.width (Balance.remainder w a)) β

def Budget (w : Magnet N) (β a B : ℝ) : Prop :=
  (∃ f : w.Frame, moment f β 4 ≤ B) ∧ (N:ℝ)^2 * residualSquare w β a ≤ B

def resource (β a B : ℝ) :=
  projectionCost (β*a) * (2*(fitCost (β*a) *
    (16*(price β a^2+1)*B + 2*Real.exp (β*a)) + 20*(1+B)))

theorem residual_nonneg (w : Magnet N) (β a : ℝ) : 0 ≤ residualSquare w β a := by
  rw [residualSquare,width_sum]
  positivity

theorem Budget.nonneg (h : Budget w β a B) : 0 ≤ B :=
  (mul_nonneg (sq_nonneg _) (residual_nonneg _ _ _)).trans h.2

theorem Budget.charge (h : Budget w β a B) (hq : w.Q = jz N) (t : ℝ) :
    chargeCost (amplitude w β a t) ≤ 20*(1+B) := by
  obtain ⟨f,hf⟩ := h.1
  exact (charge_fourth (amplitude_law f _ _ _) hq).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hf) (by norm_num))

theorem Budget.energy (h : Budget w β a B) (hq : w.Q = jz N)
    (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a) (hv : |v| ≤ |t|) :
    (N:ℝ)^2 * Packet.energy w β a (amplitude w β a v) ≤
      4*(price β a^2+1)*B*(1+t^2) := by
  have ht : ‖w.Q‖ ≤ (N:ℝ)/2 := by
    rw [hq]
    exact Homogeneous.Stability.norm_z N
  have hu : price β a^2+v^2 ≤ (price β a^2+1)*(1+t^2) := by
    linarith only [sq_le_sq.mpr hv,mul_nonneg (sq_nonneg (price β a)) (sq_nonneg t)]
  apply (mul_le_mul_of_nonneg_left (motion_width hn hβ.le ha ht v) (sq_nonneg (N:ℝ))).trans
  rw [mul_left_comm]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)) h.2
    (mul_nonneg (sq_nonneg _) (residual_nonneg _ _ _)) (by positivity)).trans_eq (by ring)

theorem Budget.cost (h : Budget w β a B) (hq : w.Q = jz N)
    (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a) (hv : |v| ≤ |t|) :
    packetCost w β a (amplitude w β a v) ≤ resource β a B * (1+t^2) := by
  have ht := mul_pos hβ ha
  have hb := h.nonneg
  have hu := h.energy hq hn hβ ha hv
  have hc := h.charge hq v
  let T := amplitude w β a v
  have he : N*(4*N*Packet.energy w β a T + 2*Real.exp (β*a)*Gaussian.step N^2*hs T^2) ≤
      (16*(price β a^2+1)*B+2*Real.exp (β*a))*(1+t^2) := by
    rw [show hs T^2 = 1 from (amplitude_law w.frame β a v).unit,mul_one,
      mul_add,mul_left_comm (N:ℝ) (2*Real.exp (β*a)),step_normal hn]
    linarith only [hu,mul_nonneg (Real.exp_pos (β*a)).le (sq_nonneg t)]
  have hc' := hc.trans (le_mul_of_one_le_right (by positivity : 0 ≤ 20*(1+B))
    (le_add_of_nonneg_right (sq_nonneg t) : 1 ≤ 1+t^2))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left he (fitCost_pos ht).le) hc')
    (by norm_num : (0:ℝ) ≤ 2)) (projectionCost_pos ht).le).trans_eq (by rw [resource]; ring)


theorem Budget.short (h : Budget w β a B) (hq : w.Q = jz N)
    (hn : 0 < N) (R v : ℝ) :
    shortMass R (amplitude w β a v) ≤ Real.sqrt (shortProbability w β R * (20*(1+B))) := by
  apply (short_cauchy _ _).trans
  rw [(amplitude_law w.frame β a v).gibbs,short_probability w hn]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h.charge hq v) (sq_nonneg _))

def windowCost (w : Magnet N) (β a B R t : ℝ) :=
  resource β a B / R +
    projectionCost (β*a)*Real.sqrt (shortProbability w β (R*(1+t^2)) * (20*(1+B)))

theorem Budget.fit (h : Budget w β a B) (s : Ladders N)
    (hq : w.Q = jz N) (hA : w.A = Spin.plane N 1)
    (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a) (hR : 0 < R) (hv : |v| ≤ |t|) :
    sqNorm (centered (β*a) (s.block (amplitude w β a v))) ≤ windowCost w β a B R t := by
  have hc := (amplitude_law w.frame β a v).commutes
  rw [hq] at hc
  have hu : 0 < R*(1+t^2) := by positivity
  apply (s.fit_cutoff hn hβ ha hu hq hA hc).trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left (h.short hq hn _ _) (projectionCost_pos
    (mul_pos hβ ha)).le)
  exact (div_le_div_of_nonneg_right (h.cost hq hn hβ ha hv) hu.le).trans_eq
    (mul_div_mul_right _ _ (by positivity : 1+t^2 ≠ 0))

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
