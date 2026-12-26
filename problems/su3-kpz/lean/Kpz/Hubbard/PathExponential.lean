import Kpz.Hubbard.Gauge
import Kpz.ThermalHierarchy.Partition
import Kpz.ThermalDefect.Extension
import Kpz.ThermalCorrected.ChainPattern

/-!
# The first spin and the total spin in the Gibbs weight

The exponential of the energy is a sum of powers with positive coefficients. The correlation of the first spin with the total spin is therefore at least the weight of one electron on the first
site after the first bond is removed. Without this bond the first site is independent of the others, and the bond changes the partition function by a bounded factor.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Lax Kpz.ThermalState Kpz.Rows Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator Nat

variable {k : ℕ}

/-- The trace of the exponential with a diagonal factor as a series of sums over closed paths. -/
theorem trace_series (f : State k → ℝ) {r : ℤ} (hr : r*r = 1) (t : Fin k → ℝ) (v : Fin (k+1) → Fin 4 → ℝ) :
    HasSum (fun n : ℕ => ((n ! : ℝ))⁻¹*∑ a, f a*(stepMatrix t v^n) a a) (trace (diagonal (fun a => (f a:ℂ))*NormedSpace.exp (chainMatrix r t v))).re := by
  let g : Obs 4 (k+1) →+ ℝ :=
    { toFun := fun Y => (trace (diagonal (fun a => (f a:ℂ))*Y)).re
      map_zero' := by rw [Matrix.mul_zero,trace_zero,Complex.zero_re]
      map_add' := fun X Y => by rw [Matrix.mul_add,trace_add,Complex.add_re] }
  have hg : Continuous g := by
    change Continuous fun Y : Obs 4 (k+1) => (trace (diagonal (fun a => (f a:ℂ))*Y)).re
    fun_prop
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (chainMatrix r t v)).map g hg
  have he : (g ∘ fun n : ℕ => ((n ! : ℂ))⁻¹•chainMatrix r t v^n) = fun n : ℕ => ((n ! : ℝ))⁻¹*∑ a, f a*(stepMatrix t v^n) a a := by
    funext n
    change (trace (diagonal (fun a => (f a:ℂ))*(((n ! : ℂ))⁻¹•chainMatrix r t v^n))).re = _
    have ht : trace (diagonal (fun a => (f a:ℂ))*chainMatrix r t v^n) = ((∑ a, f a*(stepMatrix t v^n) a a : ℝ):ℂ) := by
      rw [trace]
      push_cast
      refine sum_congr rfl fun a _ => ?_
      rw [diag_apply,diagonal_mul,chainMatrix_pow hr]
      have hs : (gauge r a:ℂ)*(gauge r a:ℂ) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (gauge_sq hr a)
      linear_combination (f a:ℂ)*(((stepMatrix t v^n) a a : ℝ):ℂ)*hs
    rw [Matrix.mul_smul,trace_smul,ht,smul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [he] at h
  exact h

/-- Whether the first site has one electron, and twice the spin of the first site times twice the total spin. -/
def firstSingle (a : State k) : ℝ := if Single (a 0) then 1 else 0
def firstSpin (a : State k) : ℝ := ((twiceSpin (a 0)*stateSpin a : ℤ):ℝ)

theorem chainMatrix_shift (r : ℤ) (t : Fin k → ℝ) (v : Fin (k+1) → Fin 4 → ℝ) (C : ℝ) :
    chainMatrix r t (fun y p => v y p+C) = chainMatrix r t v+(((k+1)*C : ℝ):ℂ)•(1 : Obs 4 (k+1)) := by
  have h (y : Fin (k+1)) : loc y (diagonal fun p => ((v y p+C : ℝ):ℂ)) = loc y (diagonal fun p => (v y p:ℂ))+(C:ℂ)•(1 : Obs 4 (k+1)) := by
    have hd : (diagonal fun p => ((v y p+C : ℝ):ℂ)) = (diagonal fun p => (v y p:ℂ))+(C:ℂ)•(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [← diagonal_one,← diagonal_smul,diagonal_add]
      congr 1
      funext p
      simp
    rw [hd,loc_add,loc_smul,loc_one]
  rw [chainMatrix,chainMatrix,sum_congr rfl fun y _ => h y,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,add_assoc]
  congr 2
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  push_cast
  rfl

/-- The bound for the Gibbs weights with and without hops across the first bond. -/
theorem exponential_bound {r : ℤ} (hr : r*r = 1) {t t' : Fin k → ℝ} (h₀ : ∀ x, 0 ≤ t' x) (ht : ∀ x, t' x ≤ t x) (hf : ∀ x : Fin k, x.castSucc = 0 → t' x = 0)
    {v : Fin (k+1) → Fin 4 → ℝ} (hs : ∀ y, v y 1 = v y 2) :
    (trace (diagonal (fun a => (firstSingle a:ℂ))*NormedSpace.exp (chainMatrix r t' v))).re ≤ (trace (diagonal (fun a => (firstSpin a:ℂ))*NormedSpace.exp (chainMatrix r t v))).re := by
  let C := ∑ y, ∑ p, |v y p|
  let w : Fin (k+1) → Fin 4 → ℝ := fun y p => v y p+C
  have hw (y p) : 0 ≤ w y p := by
    have h₁ : |v y p| ≤ C := (single_le_sum (f:=fun p => |v y p|) (fun _ _ => abs_nonneg _) (mem_univ p)).trans
      (single_le_sum (f:=fun y => ∑ p, |v y p|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ y))
    have h₂ := neg_abs_le (v y p)
    change 0 ≤ v y p+C
    linarith
  have h₁ := hasSum_le (fun n => mul_le_mul_of_nonneg_left (step_bound h₀ ht hf hw (fun y => congrArg (·+C) (hs y)) n) (inv_nonneg.mpr (Nat.cast_nonneg (n !))))
    (trace_series firstSingle hr t' w) (trace_series firstSpin hr t w)
  have h₂ (f : State k → ℝ) (t : Fin k → ℝ) : (trace (diagonal (fun a => (f a:ℂ))*NormedSpace.exp (chainMatrix r t w))).re =
      Real.exp ((k+1)*C)*(trace (diagonal (fun a => (f a:ℂ))*NormedSpace.exp (chainMatrix r t v))).re := by
    have he := Kpz.Yangian.Periodic.scalar_weight (H:=-chainMatrix r t v) (((k+1)*C : ℝ):ℂ)
    rw [Kpz.ThermalState.weight,Kpz.ThermalState.weight,one_smul,one_smul,neg_neg,neg_sub,sub_neg_eq_add,add_comm _ (chainMatrix r t v),← chainMatrix_shift] at he
    rw [he,Matrix.mul_smul,trace_smul,smul_eq_mul,← Complex.ofReal_exp,Complex.re_ofReal_mul]
  rw [h₂,h₂] at h₁
  exact le_of_mul_le_mul_left h₁ (Real.exp_pos _)

section Comparison
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A bounded change of the energy changes the partition function by a bounded factor. -/
theorem partition_change {H L : Matrix ι ι ℂ} (hH : Hᴴ = H) (hL : Lᴴ = L) : (partition H 1).re ≤ Real.exp ‖H-L‖*(partition L 1).re := by
  obtain ⟨U,hU,hu,he⟩ := Kpz.ThermalHierarchy.partition_attained hH
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Kpz.ThermalHierarchy.peierls hU hu hL) (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h₁ : (Uᴴ*H*U) i i = (Uᴴ*L*U) i i+(Uᴴ*(H-L)*U) i i := by rw [← Matrix.add_apply,← Matrix.add_mul,← Matrix.mul_add,add_sub_cancel]
  have h₂ : ‖(Uᴴ*(H-L)*U) i i‖ ≤ ‖H-L‖ := by
    have hn : ‖U‖ ≤ 1 := by
      have := CStarRing.norm_star_mul_self (x:=U)
      rw [Matrix.star_eq_conjTranspose,hU,norm_one] at this
      nlinarith [norm_nonneg U]
    have hn' : ‖Uᴴ‖ ≤ 1 := by rwa [← Matrix.star_eq_conjTranspose,norm_star]
    refine (Kpz.Experiment.abs_entry_le_norm _ i).trans ((norm_mul_le _ _).trans ?_)
    calc _ ≤ ‖Uᴴ*(H-L)‖*1 := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ ≤ ‖Uᴴ‖*‖H-L‖ := by rw [mul_one]; exact norm_mul_le _ _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hn'
  have h₃ := (Complex.abs_re_le_norm _).trans h₂
  rw [Kpz.ThermalHierarchy.diagonalEnergy,Kpz.ThermalHierarchy.diagonalEnergy,h₁,Complex.add_re]
  linarith [neg_abs_le ((Uᴴ*(H-L)*U) i i).re]

omit [Nonempty ι] in
/-- The norm of a Hermitian matrix that is equal to its third power is at most one. -/
theorem norm_cube {X : Matrix ι ι ℂ} (h : Xᴴ = X) (h₃ : X*X*X = X) : ‖X‖ ≤ 1 := by
  have h₁ {Y : Matrix ι ι ℂ} (hY : Yᴴ = Y) : ‖Y*Y‖ = ‖Y‖*‖Y‖ := by
    have := CStarRing.norm_star_mul_self (x:=Y)
    rwa [Matrix.star_eq_conjTranspose,hY] at this
  have h₂ : ‖X*X‖*‖X*X‖ = ‖X*X‖ := by
    rw [← h₁ (by rw [conjTranspose_mul,h]),← Matrix.mul_assoc,h₃]
  rw [h₁ h] at h₂
  by_contra hh
  have hh := not_le.mp hh
  nlinarith [mul_pos (lt_trans one_pos hh) (lt_trans one_pos hh),mul_lt_mul_of_pos_left hh (lt_trans one_pos hh)]

end Comparison

end Kpz.Hubbard
