module

public import Squeezing.GraphEnergyGaussianBalancePacketMeasurement

@[expose] public section

/-!
# A purely classical test for the coherent packet criterion

Twice the total variation distance compares the joint Gibbs law of
charge and spin length to the product of the Gaussian charge law and
the exact spin-length law. Convergence in this metric detects the
same threshold as the full coherent approximation.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius
open Finset
open GraphSpin (P P_commute P_idem P_hermitian P_mul casimir_P spin)
namespace Packet

variable {N j k l : ℕ}

variable {T A X Y B : Op N} {w : Magnet N} {β a z : ℝ}

variable {R θ t : ℝ} {F : ℕ → ℕ → ℝ}


def cellGap (w : Magnet N) (β a : ℝ) (j l : ℕ) :=
  gibbs w.H (P N l * C N j) β - probability N (β*a) j * gibbs w.H (P N l) β

def jointDistance (w : Magnet N) (β a : ℝ) :=
  ∑ j ∈ range (N+1), ∑ l ∈ range (N+1), |cellGap w β a j l|

theorem joint_nonneg (w : Magnet N) (β a : ℝ) : 0 ≤ jointDistance w β a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem Ladders.compare (s : Ladders N) (hq : w.Q = jz N)
    (β a t : ℝ) (F : ℕ → ℕ → ℝ) :
    (read (diagonal N F) (s.chart (s.output w β t)) -
      read (diagonal N F) (s.reference w β a t)).re =
      ∑ j ∈ range (N+1), ∑ l ∈ range (N+1), F j l * cellGap w β a j l := by
  rw [Complex.sub_re,s.diagonal_actual hq,s.diagonal_ideal]
  simp only [cellGap,mul_sub,sum_sub_distrib]

theorem Accurate.joint {s : Ladders N} (hq : w.Q = jz N) {ε : ℝ}
    (h : Accurate s w β a t ε) : jointDistance w β a < ε := by
  let F := fun j l => if 0 ≤ cellGap w β a j l then (1:ℝ) else -1
  have hf (j l : ℕ) : |F j l| ≤ 1 := by unfold F; split <;> simp
  have he := (Complex.re_le_norm _).trans_lt (h.2.1 _ (diagonal_contracts N hf))
  rw [s.compare hq] at he
  apply lt_of_eq_of_lt _ he
  unfold jointDistance
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  unfold F
  split
  · rw [one_mul,abs_of_nonneg (by assumption)]
  next hn => rw [neg_one_mul,abs_of_neg (lt_of_not_ge hn)]

theorem forbidden_diagonal (N : ℕ) (R : ℝ) :
    ∃ F, (∀ i l, |F i l| ≤ 1) ∧ diagonal N F = forbidden N R := by
  let F := fun i l =>
    if R < coordinate N i^2 then if GraphSpin.value N l ≤ N*R then (1:ℝ) else 0 else 0
  refine ⟨F,fun i l => ?_,?_⟩
  · unfold F
    split
    · split <;> simp
    simp
  funext i j
  by_cases hi : i=j
  · by_cases hh : R < coordinate N i^2
    · simp only [diagonal,forbidden,←hi,true_and,ite_true,ite_eq_left hh,
        short,F]
    simp [diagonal,forbidden,←hi,hh,F,scale,zero_coeff]
  simp [diagonal,forbidden,hi]

theorem joint_bound (hn : 0 < N) (hq : w.Q = jz N) (β a R : ℝ) :
    tail N (β*a) R * shortProbability w β R ≤ jointDistance w β a := by
  let s := ladders hn
  obtain ⟨F,hf,he⟩ := forbidden_diagonal N R
  have hx := s.compare hq β a 0 F
  rw [he,s.forbidden_zero hn,zero_sub,Complex.neg_re,Ladders.reference,
    ←s.chart_density (root_law w.frame β) hq,
    forbidden_product (chirp_unit _ _ _)] at hx
  have hc := (root_law w.frame β).commutes
  rw [hq] at hc
  rw [s.marginal_trace hc,←short_probability w hn] at hx
  rw [←neg_le_neg_iff, hx]
  unfold jointDistance
  rw [←sum_neg_distrib]
  apply sum_le_sum
  intro j _
  rw [←sum_neg_distrib]
  apply sum_le_sum
  intro l _
  have hu : |F j l * cellGap w β a j l| ≤ |cellGap w β a j l| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf j l)
  exact (neg_le_neg hu).trans (neg_abs_le _)

variable {n : ℕ → ℕ} {W : ∀ i, Magnet (n i)} {b A u : ℕ → ℝ} {B : ℝ}

theorem joint_necessary (hn : Tendsto n atTop atTop)
    (hq : ∀ᶠ i in atTop, (W i).Q = jz (n i))
    (ht : 0 < θ) (hθ : Tendsto (fun i => b i*A i) atTop (𝓝 θ))
    (h : Tendsto (fun i => jointDistance (W i) (b i) (A i)) atTop (𝓝 0)) :
    Escapes W b := by
  intro R hR
  obtain ⟨c,hc,hc'⟩ := tail_positive hn hθ ht hR.le
  have hh := h.div_const c
  rw [zero_div] at hh
  have hs : ∀ᶠ i in atTop, 0 ≤ shortProbability (W i) (b i) R := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [short_probability _ hi]
    exact sq_nonneg _
  refine squeeze_zero' hs ?_ hh
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hq,hc',hs] with i hi hi' ht' hs'
  rw [le_div_iff₀ hc,mul_comm]
  exact (mul_le_mul_of_nonneg_right ht' hs').trans (joint_bound hi hi' (b i) (A i) R)

theorem UniformPacket.joint (h : UniformPacket W b A u) (hn : Tendsto n atTop atTop)
    (hq : ∀ᶠ i in atTop, (W i).Q = jz (n i)) :
    Tendsto (fun i => jointDistance (W i) (b i) (A i)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ hx => Eventually.of_forall fun _ => hx.trans_le (joint_nonneg _ _ _)
  intro ε hε
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hq,h ε hε] with i hi hi' h'
  exact (h' (ladders hi) (u i) le_rfl).joint hi'

theorem joint_iff (hn : Tendsto n atTop atTop)
    (hb : Tendsto b atTop (𝓝 β)) (ha : Tendsto A atTop (𝓝 a)) (hβ : 0 < β) (ha' : 0 < a)
    (hq : ∀ᶠ i in atTop, (W i).Q = jz (n i))
    (hA : ∀ᶠ i in atTop, (W i).A = Spin.plane (n i) 1)
    (hB : ∀ᶠ i in atTop, Budget (W i) (b i) (A i) B) :
    Tendsto (fun i => jointDistance (W i) (b i) (A i)) atTop (𝓝 0) ↔ Escapes W b := by
  refine ⟨joint_necessary hn hq (mul_pos hβ ha') (hb.mul ha),fun h => ?_⟩
  exact ((packet_iff hn hb ha hβ ha' hq hA hB).mpr h 0).joint hn hq

theorem joint_packet_iff (hn : Tendsto n atTop atTop)
    (hb : Tendsto b atTop (𝓝 β)) (ha : Tendsto A atTop (𝓝 a)) (hβ : 0 < β) (ha' : 0 < a)
    (hq : ∀ᶠ i in atTop, (W i).Q = jz (n i))
    (hA : ∀ᶠ i in atTop, (W i).A = Spin.plane (n i) 1)
    (hB : ∀ᶠ i in atTop, Budget (W i) (b i) (A i) B) :
    Tendsto (fun i => jointDistance (W i) (b i) (A i)) atTop (𝓝 0) ↔
      ∀ t : ℝ, UniformPacket W b A (fun _ => t) :=
  (joint_iff hn hb ha hβ ha' hq hA hB).trans (packet_iff hn hb ha hβ ha' hq hA hB).symm

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
