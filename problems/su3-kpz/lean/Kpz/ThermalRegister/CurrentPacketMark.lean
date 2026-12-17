import Kpz.ThermalRegister.CurrentPacketNorm
import Kpz.ThermalCurrent.MarkedCut

/-!
# A marked spin test with an arbitrary space for the suffix

The exponential moment of the length distribution absorbs
the possible growth inside the marked part. All further sites
are treated by the absolute norm bound on the free suffix.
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


def shortPair (η : Bond d) (β : ℝ) (R : Gate α d) (Q ρ : Mat α) (χ : ℝ)
    (m : Mark) (j : ℤ) := ((χ:ℂ)⁻¹) * partialPair η β R Q ρ .spin m j

include hχ in
theorem partial_bound (η : Bond d) (β : ℝ) (R : Gate α d) (Q ρ : Mat α) (m : Mark) (j : ℤ)
    (_ : -(Mark.left m:ℤ) ≤ j) (_ : j < Mark.endpoint m) :
    ‖shortPair η β R Q ρ χ m j‖ ≤ χ⁻¹ * (‖ρ‖ * (‖Q‖ * ‖Q‖)) * (Mark.width m:ℝ)^0 := by
  rw [shortPair,norm_mul,norm_inv,Complex.norm_of_nonneg hχ.le,pow_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (partialPair_norm η β R Q ρ .spin m j) (by positivity)

def complete (η : Bond d) (β : ℝ) (L : Law) (R : Gate α d) (Q ρ : Mat α) (χ : ℝ)
    (φ : X →L[ℂ] Mat α) (m : Mark) : X →L[ℂ] ℂ :=
  ((L.mark m:ℂ) * (χ:ℂ)⁻¹) • (fullPair η β R Q ρ .spin m).comp φ

def cost (χ : ℝ) (Q ρ : Mat α) (M : ℝ) := χ⁻¹ * ‖ρ‖ * ‖Q‖ * M

include hχ hp hg in
lemma complete_bound (η : Bond d) (β : ℝ) (L : Law) (Q ρ : Mat α) (hm : 0 ≤ M) (m : Mark) :
    ‖complete η β L R Q ρ χ φ m‖ ≤
      cost χ Q ρ M * (L.mark m * Real.exp (Mark.width m * a)) := by
  have hw := (L.mark_pos m).le
  have he := hg (Mark.width m)
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold cost; positivity)
  intro x
  change ‖((L.mark m:ℂ)*(χ:ℂ)⁻¹) • fullPair η β R Q ρ .spin m (φ x)‖ ≤ _
  rw [norm_smul,norm_mul,norm_inv,Complex.norm_of_nonneg hχ.le,Complex.norm_of_nonneg hw,
    fullPair_apply]
  have hh := (Insertion.spin.local_bound R Q (Mark.bounds m))
  have hr := rate_nonneg R
  refine (mul_le_mul_of_nonneg_left (sweep_pair R (φ x) ρ
    (Mark.nonnegative η β m) (Mark.normalized η β m) _) (by positivity)).trans ?_
  change ‖_‖ ≤ ‖Q‖ at hh
  unfold cost
  have := normalizedHS_nonneg (φ x)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hh
    (mul_le_mul (hp x) he (by positivity) (by positivity)) (by positivity)
    (norm_nonneg _)) (norm_nonneg _)) (by positivity)).trans_eq (by ring)

def markedSpin (η : Bond d) (β : ℝ) (Q ρ : Mat α) (hχ : 0 < χ) (hm : 0 ≤ M)
    (hp : ∀ x, normalizedHS (φ x) ≤ M * ‖x‖)
    (hg : ∀ n : ℕ, (1+rate R)^n ≤ Real.exp (n*a))
    (hs : Summable (fun m => L.mark m * Real.exp (Mark.width m * a))) :
    Marked Mark X where
  right := Mark.endpoint
  L := complete η β L R Q ρ χ φ
  absolute := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (complete_bound hχ hp hg η β L Q ρ hm) (hs.mul_left _)

variable (hm : 0 ≤ M) (hy : Summable (fun n => ‖Y n‖))
    (hφ : ∀ n, φ (Y n) = suffix η β R Q n)

include hp hg hs hm hy hφ hχ in
theorem decomposition (j : ℤ) :
    (χ:ℂ)⁻¹ * pairSeries η β L R Q ρ .spin j =
      L.early (shortPair η β R Q ρ χ) j +
        (markedSpin η β Q ρ hχ hm hp hg hs).signal Y j := by
  have h₁ : Summable (fun m => (L.mark m:ℂ) * Mark.short (shortPair η β R Q ρ χ) m j) :=
    ((L.short_pairs (by positivity)
      (partial_bound hχ η β R Q ρ)).prod_symm.prod_factor j).of_norm
  let A := markedSpin η β Q ρ hχ hm hp hg hs
  have h₂ : Summable (fun m => A.entry Y m j) := ((A.pairs hy).prod_symm.prod_factor j).of_norm
  rw [pairSeries,← tsum_mul_left,Law.early,Marked.signal,← h₁.tsum_add h₂]
  refine tsum_congr fun m => ?_
  simp only [A,markedSpin,Marked.entry,delayed,complete,smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,hφ,Mark.short,shortPair]
  by_cases hl : j < -(Mark.left m:ℤ)
  · have hr : j < Mark.endpoint m := by unfold Mark.endpoint; omega
    simp [hl,not_le.mpr hl,not_le.mpr hr]
  by_cases hr : j < Mark.endpoint m
  · simp only [hl,hr,not_le.mpr hr,not_lt.mp hl,true_and,
      ite_false,ite_true,add_zero]
    ring
  · simp only [hl,hr,not_lt.mp hr,and_false,ite_false,ite_true,mul_zero,zero_add]
    ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Kpz.ThermalTransport.Equilibrium H} {b : H}

def exponentialCost (L : Law) (a : ℝ) :=
  ∑' m, L.mark m * Real.exp (Mark.width m * a)

lemma exponentialCost_nonneg (L : Law) (a : ℝ) : 0 ≤ exponentialCost L a :=
  tsum_nonneg fun m => mul_nonneg (L.mark_pos m).le (Real.exp_pos _).le

include hp hg hs hm hy hφ hχ in
theorem packet_sq (hb : ∀ j : ℤ, 0 ≤ j → (χ:ℂ) * ⟪b,E.T j b⟫_ℂ =
    pairSeries η β L R Q ρ .spin j) (k : ℝ) (W : ℕ) :
    ‖E.packet k W b‖^2 ≤ 2 *
      (χ⁻¹ * (‖ρ‖ * (‖Q‖ * ‖Q‖)) * L.widthMoment 1 +
        cost χ Q ρ M * exponentialCost L a * ∑' n, ‖Y n‖) := by
  let A := markedSpin η β Q ρ hχ hm hp hg hs
  have he := L.early_nat_bound (by positivity) (partial_bound hχ η β R Q ρ)
  have hx (j : ℕ) : ⟪b,E.T j b⟫_ℂ = L.early (shortPair η β R Q ρ χ) j +
      A.signal Y j := by
    rw [← decomposition hχ hp hg hs hm hy hφ,← hb _ (by positivity),
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hχ.ne')]
  refine (A.packet hy he.1 hx k W).trans (mul_le_mul_of_nonneg_left
    (add_le_add he.2 (mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun n => norm_nonneg _)))
    (by norm_num))
  rw [exponentialCost,← tsum_mul_left]
  exact A.absolute.tsum_le_tsum (complete_bound hχ hp hg η β L Q ρ hm) (hs.mul_left _)

lemma packet_scale {p q χ W A K c r Λ M Y : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hχ : 0 < χ) (hw : 0 ≤ W) (ha : 0 ≤ A)
    (hk : 0 ≤ K) (hc : 0 ≤ c)
    (hr : 1 ≤ r) (hp' : p ≤ 2) {x : ℝ} (hq' : q ≤ r*x)
    (hy : M*Y ≤ 4*K*(Λ*r)^2*(c*q)) :
    2 * (χ⁻¹ * (p * (q*q)) * W + χ⁻¹*p*q*M*A*Y) ≤
      4*χ⁻¹*x^2*(W + 4*A*K*Λ^2*c)*(r^2)^2 := by
  have hr' : 0 ≤ r := zero_le_one.trans hr
  have hr'' : 1 ≤ r^2 := one_le_pow₀ hr
  calc
    _ = 2*χ⁻¹*p*(q^2 * W + q*A*(M*Y)) := by ring
    _ ≤ 2*χ⁻¹*p*(q^2 * W + q*A*(4*K*(Λ*r)^2*(c*q))) := by gcongr
    _ = 2*χ⁻¹*p*q^2*(W + 4*A*K*Λ^2*c*r^2) := by ring
    _ ≤ 2*χ⁻¹*2*(r*x)^2*(W*r^2 + 4*A*K*Λ^2*c*r^2) := by
      have : W ≤ W*r^2 := le_mul_of_one_le_right hw hr''
      gcongr
    _ = _ := by ring


end SpinPacket
end Kpz.ThermalRegister.Response

