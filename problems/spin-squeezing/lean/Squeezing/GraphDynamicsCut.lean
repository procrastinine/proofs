module

public import Squeezing.GraphDynamicsCoercive

@[expose] public section

/-!
# Compression to a range of total spins
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


variable {R C a b : ℝ} {A : Op N} {L d : ℕ} {x y : Space N}

/-- Retain only the spin deficits at most L. -/
def cut (N L : ℕ) : Op N := weight N (fun l => if l ≤ L then 1 else 0)

def restrict (A : Op N) (L : ℕ) := cut N L * A * cut N L

def Above (L : ℕ) (v : Space N) : Prop := ∀ l, l < L → P N l v = 0

theorem cut_symm (N L : ℕ) : (cut N L).toLinearMap.IsSymmetric := weight_symm _ _

theorem cut_P (L l : ℕ) (v : Space N) :
    P N l (cut N L v) = if l ≤ L then P N l v else 0 := by
  rw [cut,P_weight]
  split <;> simp

theorem below_cut (L : ℕ) (v : Space N) : Below L (cut N L v) := by
  intro l hl
  rw [cut_P,ite_eq_right (not_le.mpr hl)]

theorem off_above (L : ℕ) (v : Space N) : Above (L+1) (v-cut N L v) := by
  intro l hl
  rw [map_sub,cut_P,ite_eq_left (show l ≤ L by omega),sub_self]

theorem Below.mono (h : Below l x) (hl : l ≤ k) : Below k x :=
  fun i hi => h i (hl.trans_lt hi)

theorem Above.mono (h : Above l x) (hl : k ≤ l) : Above k x :=
  fun i hi => h i (hi.trans_le hl)

theorem Below.invariant (h : Below L x) {U : Op N} (hu : Commute (casimir N) U) :
    Below L (U x) := by
  intro l hl
  change (P N l * U) x = 0
  rw [(P_commute l hu).eq,mul_apply_eq_comp,h l hl,map_zero]

theorem below_zero {v : Space N} (hv : P N 0 v = v) : Below 0 v := by
  intro l hl
  rw [←hv,P_diff (ne_of_gt hl)]

theorem P_ext (h : ∀ l, P N l x = P N l y) : x = y := by
  have he := Finset.sum_congr (s₁:=Finset.range (N+1)) rfl (fun l _ => h l)
  rwa [P_expand,P_expand] at he

theorem Below.fixed (h : Below L x) : cut N L x = x := by
  apply P_ext
  intro l
  rw [cut_P]
  split
  · rfl
  exact (h l (by omega)).symm

theorem cut_id (L : ℕ) (v : Space N) : cut N L (cut N L v) = cut N L v :=
  (below_cut L v).fixed

theorem cut_norm (L : ℕ) (v : Space N) : ‖cut N L v‖ ≤ ‖v‖ := by
  have ht := re_inner_le v (cut N L v)
  rw [←cut_id L v,←(cut_symm N L).apply_clm,cut_id,Ward.norm_square] at ht
  exact le_of_sq_le_sq (by nlinarith [norm_nonneg v,norm_nonneg (cut N L v)]) (norm_nonneg v)

theorem shifted_cut (L : ℕ) (v : Space N) (hR : 0 ≤ R) :
    expval (shifted N R) (cut N L v) ≤ expval (shifted N R) v := by
  rw [shifted,form_weight,form_weight,moment,moment]
  apply Finset.sum_le_sum
  intro l _
  rw [cut_P]
  split
  · exact le_rfl
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  positivity

theorem cut_commute (L : ℕ) (ha : Commute (casimir N) A) :
    Commute (cut N L) A := weight_commute _ ha

theorem cut_band (N L : ℕ) : Band 0 (cut N L) :=
  Band.invariant (cut_commute L (Commute.refl (casimir N))).symm

theorem restrict_apply (A : Op N) (L : ℕ) (v : Space N) :
    restrict A L v = cut N L (A (cut N L v)) := rfl

theorem restrict_form (A : Op N) (L : ℕ) (v : Space N) :
    expval (restrict A L) v = expval A (cut N L v) := by
  rw [expval,restrict_apply,←(cut_symm N L).apply_clm,expval]

theorem Controlled.compress (h : Controlled A R C) (L : ℕ) :
    Controlled (restrict A L) R C := by
  refine ⟨h.radius,h.scale,?_,?_,?_⟩
  · intro v w
    change ⟪restrict A L v,w⟫_ℂ = ⟪v,restrict A L w⟫_ℂ
    rw [restrict_apply,restrict_apply,(cut_symm N L).apply_clm,h.symm.apply_clm,
      (cut_symm N L).apply_clm]
  · exact ((cut_band N L).mul h.band).mul (cut_band N L)
  intro v
  rw [restrict_form]
  exact (h.form _).trans (mul_le_mul_of_nonneg_left (shifted_cut L v
    (zero_le_one.trans h.radius)) h.scale)

theorem Coercive.compress (h : Coercive A L R a b) :
    Coercive (restrict A L) L R a b := by
  intro v hv
  rw [restrict_form,hv.fixed]
  exact h _ hv

theorem Below.band (h : Below k x) (hb : Band d A) : Below (k+d) (A x) := by
  intro l hl
  have he := congrArg (fun v => P N l (A v)) (P_expand x)
  rw [map_sum,map_sum] at he
  rw [←he]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : k < i
  · rw [h i hi,map_zero,map_zero]
  exact DFunLike.congr_fun (hb (l:=l) (k:=i) (by omega)) x

theorem Above.band (h : Above k x) (hb : Band d A) : Above (k-d) (A x) := by
  intro l hl
  have he := congrArg (fun v => P N l (A v)) (P_expand x)
  rw [map_sum,map_sum] at he
  rw [←he]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i < k
  · rw [h i hi,map_zero,map_zero]
  exact DFunLike.congr_fun (hb (l:=l) (k:=i) (by omega)) x

theorem Above.diff (hx : Above k x) (hy : Above k y) (z : ℂ) :
    Above k (z • x - y) := by
  intro i hi
  rw [map_sub,map_smul,hx i hi,hy i hi,smul_zero,sub_zero]

theorem Below.diff (hx : Below k x) (hy : Below k y) (z : ℂ) :
    Below k (z • x - y) := by
  intro i hi
  rw [map_sub,map_smul,hx i hi,hy i hi,smul_zero,sub_zero]

theorem Below.shifted_norm (hx : Below k x) (hR : 0 ≤ R) :
    ‖shifted N R x‖ ≤ (k + R) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [shifted,norm_weight,moment,mul_pow,←resolution x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  by_cases hk : k < l
  · simp only [hx l hk,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,le_refl]
  have h : (l:ℝ) ≤ k := by exact_mod_cast (not_lt.mp hk)
  gcongr

theorem Above.shifted_form (hx : Above k x) (hR : 0 ≤ R) :
    (k:ℝ) * ‖x‖^2 ≤ expval (shifted N R) x := by
  rw [shifted,form_weight,moment,←resolution x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  by_cases hk : l < k
  · simp only [hx l hk,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,le_refl]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact le_add_of_le_of_nonneg (by exact_mod_cast not_lt.mp hk) hR

end Squeezing.GraphDynamics
