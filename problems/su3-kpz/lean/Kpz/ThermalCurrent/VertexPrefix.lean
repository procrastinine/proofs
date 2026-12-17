import Kpz.ThermalCurrent.VertexStack

/-!
# Removing gates outside a support interval

Gates to the right disappear exactly. Gates to the left commute
with a test at the endpoint and affect it only through their
commutators with the scattering gate at that endpoint.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {γ : Type} [Fintype γ] [DecidableEq γ]

namespace Turn

open scoped MatrixOrder ComplexOrder

variable {R : Gate α d} {c : ℂ} {H : Fin N → Matrix α α ℂ}
    {ε : ℝ} {P : Obs d n} {X : Joint γ d n}

theorem trim (R : Gate α d) {k : ℕ} (hk : k ≤ n) {Y : Joint α d n}
    (hc : ∀ i : Fin n, k ≤ (i:ℕ) → Commute Y (R.Rg i)) :
    R.Ugᴴ * Y * R.Ug = (R.Uk k)ᴴ * Y * R.Uk k := by
  rw [← R.Uk_eq_Ug]
  suffices he : ∀ l, k ≤ l → l ≤ n → (R.Uk l)ᴴ * Y * R.Uk l = (R.Uk k)ᴴ * Y * R.Uk k from
    he n hk le_rfl
  intro l hl
  induction l,hl using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ l hl ih =>
    intro h
    rw [R.Uk_succ h,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc Y,(hc _ hl).eq,← Matrix.mul_assoc (R.Rg _)ᴴ,
      ← Matrix.mul_assoc (R.Rg _)ᴴ,(R.Rg_unitary _).1, Matrix.one_mul,
      ← Matrix.mul_assoc]
    exact ih (by omega)

variable [NeZero d] [Nonempty α]

theorem prefix_ad (R : Gate α d) (k : ℕ) (hk : k ≤ n) {Y : Joint α d n}
    (hc : ∀ i : Fin n, (i:ℕ) < k → ‖adM Y (R.Rg i)‖ ≤ ε) :
    ‖adM Y (R.Uk k)‖ ≤ (k:ℝ) * ε := by
  induction k with
  | zero => simp [Gate.Uk,ad_apply]
  | succ k ih =>
    rw [R.Uk_succ hk, ad_mul, Nat.cast_succ, add_mul, one_mul, add_comm ((k:ℝ) * ε)]
    refine (norm_add_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
    rw [norm_unitary (R.Uk_unitary _).1,norm_unitary (R.Rg_unitary _).1,mul_one,one_mul]
    exact add_le_add (hc _ (by simp)) (ih (by omega) (fun i hi => hc i (by omega)))


theorem adjoint_comm {U A Y : Joint α d n} (ha : Valid A) (hc : Commute U Y) :
    ‖adM U (Aᴴ * Y * A)‖ ≤ 2 * ‖Y‖ * ‖adM A U‖ := by
  rw [ad_mul U (Aᴴ * Y),ad_mul U Aᴴ,ad_eq_zero hc.eq,Matrix.mul_zero,add_zero]
  have he : ‖adM U Aᴴ‖ = ‖adM A U‖ := by rw [ha.1,map_neg,norm_neg,ad_skew,norm_neg]
  refine (norm_add_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
  rw [norm_unitary ha.2, mul_one]
  refine (add_le_add (norm_mul_le _ _) (mul_le_mul_of_nonneg_right
    (norm_mul_le _ _) (norm_nonneg _))).trans_eq ?_
  rw [he,l2_opNorm_conjTranspose,norm_unitary ha.2,ad_skew U A,norm_neg]
  ring

set_option maxHeartbeats 400000 in
theorem spin_trim (R : Gate α d) (hz : ∀ i : Fin n, Valid (R.Rg i))
    (j : Fin n) (q : One d)
    (hc : ∀ i : Fin n, i ≠ j → ‖adM (R.Rg j) (R.Rg i)‖ ≤ ε) :
    ‖R.Ugᴴ * siteHom α _ (loc j q) * R.Ug -
      (R.Rg j)ᴴ * siteHom α _ (loc j q) * R.Rg j‖ ≤ 2 * ‖q‖ * ((j:ℝ) * ε) := by
  let M := siteHom α _ (loc j q)
  have hu := R.Uk_unitary (r:=n) j
  have hm : ‖M‖ ≤ ‖q‖ := (norm_siteHom _ _).trans (Kpz.Experiment.norm_loc_op_le _ _)
  have ht : ∀ i : Fin n, j.val+1 ≤ i.val → Commute M (R.Rg i) :=
    fun i hi => (R.commute_siteHom_Rg (loc_comm_eu (by omega : j ≠ i) q)).1
  have hd := prefix_ad R j (le_of_lt j.isLt)
    (Y := R.Rg j) (fun i hi => hc i (by omega))
  rw [trim R j.isLt ht, R.Uk_succ j.isLt, conjTranspose_mul]
  change ‖(R.Uk j)ᴴ * (R.Rg j)ᴴ * M * (R.Rg j * R.Uk j) -
    (R.Rg j)ᴴ * M * R.Rg j‖ ≤ _
  have he := sandwich_ad hu.1 ((R.Rg j)ᴴ * M * R.Rg j)
  refine le_trans ?_ (he.trans ?_)
  · simp only [Matrix.mul_assoc,le_refl]
  rw [ad_skew,norm_neg]
  exact (adjoint_comm (hz j) (R.commute_loc_Uk j.isLt q).1.symm).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hd (norm_nonneg _) (by positivity))

end Turn
end Kpz.ThermalCurrent
