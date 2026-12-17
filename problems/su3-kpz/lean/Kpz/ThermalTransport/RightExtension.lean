import Kpz.ThermalTransport.RowError

/-!
# Extending a sweep to the right

For a reverse sweep the fresh sites follow the original interval.
Both the residual of an arbitrary input and the residual for a
register matrix alone factor through the final register. Prefix
observables commute with the added gates.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] {d n m k : ℕ} [NeZero d]
    (R : Gate α d)

omit [NeZero d] in
theorem commute_suffix {X : Obs d n} (hx : Before m X) (k : ℕ) :
    Commute (siteHom α _ X) (R.Pk m k) ∧ Commute (siteHom α _ X) (R.Pk m k)ᴴ := by
  induction k with
  | zero => simp [Gate.Pk]
  | succ k ih =>
    rw [Gate.Pk]
    split_ifs with h
    · have he := R.commute_siteHom_Rg (j := (⟨m+k,h⟩ : Fin n)) (Y := X)
        (fun a b => hx _ (by simp) a b)
      rw [Matrix.conjTranspose_mul]
      exact ⟨he.1.mul_right ih.1,ih.2.mul_right he.2⟩
    · rw [Matrix.one_mul]
      exact ih

theorem suffix_unitary (h : m+k ≤ n) :
    R.Pk (r := n) m k * (R.Pk m k)ᴴ = 1 ∧ (R.Pk (r := n) m k)ᴴ * R.Pk m k = 1 := by
  rw [← pad_full R h,← pad_star,← pad_mul _ _ h,← pad_mul _ _ h,
    R.Ug_unitary.1,R.Ug_unitary.2,pad_one]
  exact ⟨rfl,rfl⟩

def extendRight (n k : ℕ) : Joint α d m →ₗ[ℂ] Joint α d n where
  toFun M := R.Pk m k * pad n 0 M * (R.Pk m k)ᴴ
  map_add' _ _ := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem extendRight_eq (M : Joint α d m) :
    extendRight R n k M = R.Pk m k * pad n 0 M * (R.Pk m k)ᴴ := rfl

theorem extendRight_site (h : m+k ≤ n) (X : Obs d m) :
    extendRight R n k (siteHom α _ X) = siteHom α _ (padL d 0 n 0 m X) := by
  have hb : Before m (padL d 0 n 0 m X) := (pad_before _).weaken (by omega)
  rw [extendRight_eq,pad_site,← (commute_suffix R hb k).1.eq,Matrix.mul_assoc,
    (suffix_unitary R h).1,Matrix.mul_one]

/-- Sweep a register matrix from left to right. -/
def rightRegister (A : Matrix α α ℂ) (k : ℕ) : Joint α d k := R.Ug * auxHom α _ A * R.Ugᴴ

theorem extendRight_product (h : m+k ≤ n) (X : Obs d m) (A : Matrix α α ℂ) :
    extendRight R n k (siteHom α _ X * auxHom α _ A) =
      siteHom α _ (padL d 0 n 0 m X) * pad n m (rightRegister R A k) := by
  have hb : Before m (padL d 0 n 0 m X) := (pad_before _).weaken (by omega)
  rw [extendRight_eq,pad_mul _ _ (by omega : 0+m ≤ n),pad_site,pad_aux,
    rightRegister,pad_mul _ _ h,pad_mul _ _ h,pad_star,pad_full R h,pad_aux,
    ← Matrix.mul_assoc _ (siteHom _ _ _),← (commute_suffix R hb k).1.eq]
  simp only [Matrix.mul_assoc]

variable [Nonempty α]

theorem extendRight_full (M : Joint α d m) (h : m+k ≤ n) :
    extendRight R n k (R.Ug * M * R.Ugᴴ) =
      R.Uk (m+k) * pad n 0 M * (R.Uk (m+k))ᴴ := by
  have hm : 0 + m ≤ n := by omega
  rw [extendRight_eq,pad_mul _ _ hm,pad_mul _ _ hm,pad_star,pad_prefix R (by omega),
    R.Uk_add,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem rightRegister_step (A : Matrix α α ℂ) (m k : ℕ) :
    rightRegister R A (m+k) = extendRight R (m+k) k (rightRegister R A m) := by
  rw [rightRegister,rightRegister,extendRight_full R _ le_rfl,pad_aux,R.Uk_eq_Ug]

theorem rightRegister_residual (A : Matrix α α ℂ) (m k : ℕ) :
    residual (rightRegister R A (m+k)) =
      residual (extendRight R (m+k) k (residual (rightRegister R A m))) := by
  rw [rightRegister_step R A m k,residual_eq (rightRegister R A m),map_sub,map_sub,
    extendRight_site R le_rfl,residual_eq (siteHom _ _ _),Gate.ptrA_siteHomG,sub_self,sub_zero]

omit [Nonempty α] in
theorem extendRight_blocks (h : m+k ≤ n) (M : Joint α d m) :
    residual (extendRight R n k M) =
      ∑ a, ∑ b, siteHom α _ (padL d 0 n 0 m (block a b M)) *
        pad n m (residual (rightRegister R (Matrix.single a b 1) k)) := by
  conv_lhs => rw [decompose M]
  simp_rw [map_sum,extendRight_product R h,residual_site,residual_pad]

theorem extendRight_bound (η : Bond d) (β : ℝ) (h : m+(k+1) ≤ n+1) (M : Joint α d m) :
    thermal η β (residual (extendRight R (n+1) (k+1) M)) ≤
      ‖M‖ * ∑ a, ∑ b, correctionBound η (β/2)^4 *
        thermal η β (residual (rightRegister R (Matrix.single a b 1) (k+1))) := by
  rw [extendRight_blocks R h]
  simp only [Finset.mul_sum]
  refine (thermal_sum _ _ _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (thermal_sum _ _ _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (thermal_left _ _ _ _).trans (mul_le_mul ?_ ?_ (thermal_nonneg _ _ _) (norm_nonneg _))
  · exact (norm_siteHom _ _).trans ((Kpz.Experiment.norm_padL_le (by omega) _ _).trans
      (norm_block M a b))
  · exact thermal_pad η β h _

end Kpz.ThermalTransport.Auxiliary
