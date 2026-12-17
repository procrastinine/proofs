import Kpz.ThermalTransport.ColourPivot

/-!
# A uniform interior estimate from local difference bounds

Each order of the expansion has geometric decay in the state norm.
Only the pivot of a remainder term has to be summed freely, resulting
in a cost linear in the number of sites.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent.Sparse
open Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Difference

variable {α : Type} [Fintype α] [DecidableEq α] {d n N J k l : ℕ} [NeZero d]
    {G : LieAlg N} {V : Rep G (Fin d)} {P : Obs d n} {B : Finset (Fin n)}
    {L : List (Finset (Fin n))} {R : Gate α d} {Q : Fin N → Obs d n}
    {M μ θ : ℝ}

theorem halves (J : ℕ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∑ m ∈ range (J+1), A / 2^m * D ≤ A * 2 * D := by
  have h : ∑ m ∈ range (J+1), ((2:ℝ)⁻¹)^m ≤ 2 := by
    refine (Summable.sum_le_tsum _ (fun i _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hD
  simp_rw [div_eq_mul_inv,← inv_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h hA

def normConstant (M : ℝ) := M*sqrt sumConstant*(2+exp 1)

theorem normConstant_nonneg (hM : 0 ≤ M) : 0 ≤ normConstant M := by
  unfold normConstant
  positivity

theorem rate_bound_of_represented (hp : 0 ≤ P) (hn : ntr P = 1) (hi : Independent V P l univ L)
    (hc : Control R Q B J θ μ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M)
    (hb : Represented B L) (h₀ : 1 ≤ n) (ha : activity l (2*weight θ μ J k) * sqrt n ≤ 1)
    (a : Fin N) :
    blockNorm P ((R.TcU^[k]) (Q a)) ≤ normConstant M * (rate θ ^ k + (n:ℝ) / 2^J) := by
  have hM := (norm_nonneg _).trans hQ
  have hr := rate_nonneg hθ
  have near : blockNorm P (∑ m ∈ range (J+1),
      ∑ S ∈ Bᶜ.powersetCard m, mixed B S (power R (Q a) k)) ≤
      M*(rate θ)^k * 2 * sqrt sumConstant := by
    refine (blockNorm_sum hp _ _).trans ((sum_le_sum ?_).trans
      (halves J (by positivity) (sqrt_nonneg _)))
    intro m hm
    exact order_terms_of_represented hp hn hi hc hθ hθ' hμ hQ hb h₀ ha a (Nat.le_of_lt_succ (mem_range.mp hm))
  have far : blockNorm P (∑ i ∈ Bᶜ, ∑ S ∈ (Ioi i \ B).powersetCard J,
      mixed (B ∪ Iio i) (insert i S) (power R (Q a) k)) ≤
      (n:ℝ) * (M*exp 1 / 2^J * sqrt sumConstant) := by
    refine (blockNorm_sum hp _ _).trans ((sum_le_sum fun i hi' =>
      pivot_terms_of_represented hp hn hi hc hθ hθ' hμ hQ hb h₀ ha a hi').trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have hcard : Bᶜ.card ≤ n := by simpa using card_le_univ Bᶜ
    gcongr
    · norm_num
    · omega
  rw [← power_full,full B J (power R (Q a) k)]
  refine (blockNorm_add hp _ _).trans ((add_le_add near far).trans ?_)
  rw [normConstant,mul_add]
  apply add_le_add
  · calc
      _ = M * sqrt sumConstant * 2 * rate θ ^ k := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (exp_pos _).le
  · calc
      _ = M * sqrt sumConstant * exp 1 * (n / 2^J) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by norm_num)

theorem rate_linear_of_represented (hp : 0 ≤ P) (hn : ntr P = 1) (hi : Independent V P l univ L)
    (hc : Control R Q B J θ μ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M)
    (hb : Represented B L) (h₀ : 1 ≤ n) (ha : activity l (2*weight θ μ J k) * sqrt n ≤ 1)
    (z : Fin N → ℂ) :
    blockNorm P ((R.TcU^[k]) (∑ a, z a • Q a)) ≤
      ((∑ a, ‖z a‖) * normConstant M) * (rate θ ^ k + (n:ℝ) / 2^J) := by
  have hl (k : ℕ) : (R.TcU^[k]) (∑ a, z a • Q a) =
      ∑ a, z a • (R.TcU^[k]) (Q a) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply',ih,Gate.TcU_sum,Gate.TcU_smul]
  rw [hl]
  refine (blockNorm_sum hp _ _).trans ?_
  rw [mul_assoc,Finset.sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [blockNorm_smul hp]
  exact mul_le_mul_of_nonneg_left (rate_bound_of_represented hp hn hi hc hθ hθ' hμ hQ hb h₀ ha a) (norm_nonneg _)

theorem rate_bound (hp : 0 ≤ P) (hn : ntr P = 1) (hi : Independent V P l univ L)
    (hc : Control R Q B J θ μ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M)
    (hb : B.card ≤ 2) (h₀ : 1 ≤ n) (ha : activity l (2*weight θ μ J k) * sqrt n ≤ 1)
    (a : Fin N) :
    blockNorm P ((R.TcU^[k]) (Q a)) ≤ normConstant M * (rate θ ^ k + (n:ℝ) / 2^J) :=
  rate_bound_of_represented hp hn hi hc hθ hθ' hμ hQ (Represented.small hb) h₀ ha a

theorem rate_linear (hp : 0 ≤ P) (hn : ntr P = 1) (hi : Independent V P l univ L)
    (hc : Control R Q B J θ μ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hQ : ‖Q‖ ≤ M)
    (hb : B.card ≤ 2) (h₀ : 1 ≤ n) (ha : activity l (2*weight θ μ J k) * sqrt n ≤ 1)
    (z : Fin N → ℂ) :
    blockNorm P ((R.TcU^[k]) (∑ a, z a • Q a)) ≤
      ((∑ a, ‖z a‖) * normConstant M) * (rate θ ^ k + (n:ℝ) / 2^J) :=
  rate_linear_of_represented hp hn hi hc hθ hθ' hμ hQ (Represented.small hb) h₀ ha z

end Kpz.ThermalTransport.Difference
