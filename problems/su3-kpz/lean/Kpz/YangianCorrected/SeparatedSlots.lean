import Kpz.YangianCorrected.SlotCompression

/-!
# Independent physical intervals in distinct auxiliary positions
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}


open Finset
variable {N : ℕ → Block A}

omit [Algebra ℂ B] in
lemma pointwise {M N : PowerSeries B}
    (h : ∀ i j, Commute (coeff i M) (coeff j N)) : Commute M N := by
  change M*N = N*M
  ext n
  rw [coeff_mul,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub_one,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
  exact h _ _

lemma independent {M N : ℕ → B} (h : ∀ i j, Commute (M i) (N j))
    (s : ℕ) (c d : ℂ) : Commute (substitute s c M) (substitute s d N) := by
  apply pointwise
  intro i j
  simp only [substitute,coeff_mk]
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
  exact ((h a b).smul_left _).smul_right _

namespace Slots

variable (R : Slots A B s) {i k : Fin s}

theorem commute_factor (hm : Separate M N) (hi : i ≠ k) (c d : ℂ) :
    Commute (R.factor M i c) (R.factor N k d) := by
  unfold factor slotSeries
  apply independent
  intro m n
  simp only [Function.comp_apply,atSlot,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,
    OneHom.coe_mk]
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ =>
    Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  have hp : Commute (R.physical (M m a b)) (R.physical (N n u v)) :=
    (show Commute (M m a b) (N n u v) from hm ..).map R.physical
  exact (hp.mul_right (R.commute k _ _ _)).mul_left
    ((Commute.symm (R.commute i _ _ _)).mul_right (R.separate i k hi _ _ _ _))

theorem factor_product (M N : ℕ → Block A) (hs : 0 < s) (i : Fin s) (c : ℂ) :
    R.factor (convolution M N) i c = R.factor M i c * R.factor N i c := by
  unfold factor slotSeries
  rw [substitute_map,substitute_product hs,map_mul,← substitute_map,← substitute_map]


theorem list_product (hm : Separate M N) (hs : 0 < s) {l : List (Fin s)}
    (hl : l.Nodup) :
    (l.map fun i => R.factor (convolution M N) i (label i)).prod =
      (l.map fun i => R.factor M i (label i)).prod *
      (l.map fun i => R.factor N i (label i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hv : Commute (R.factor N i (label i))
        (l.map fun j => R.factor M j (label j)).prod := by
      apply Commute.list_prod_right
      intro Y hY
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hY
      exact R.commute_factor hm.flip (show i ≠ j by rintro rfl; exact hi hj) _ _
    simp only [List.map_cons,List.prod_cons,ih hl]
    rw [R.factor_product M N hs,mul_assoc,mul_assoc]
    rw [← mul_assoc (R.factor N i (label i)),hv.eq,mul_assoc]

theorem whole_product (hm : Separate M N) (hs : 0 < s) :
    R.whole (convolution M N) = R.whole M * R.whole N := by
  simpa only [whole,product,List.ofFn_eq_map] using R.list_product hm hs (List.nodup_finRange s)

theorem compressed_product {B' : Type*} [Ring B'] [Algebra ℂ B'] {κ : B →ₗ[ℂ] B'}
    {E : B} (hp : R.Projects E) (hk : Corner κ E)
    (hm : Separate M N) (hn : Solution q j N) (hs : 0 < s) :
    compress κ (R.whole (convolution M N)) =
      compress κ (R.whole M) * compress κ (R.whole N) := by
  rw [R.whole_product hm hs,hk.closed _ _ (hp.fixes hn hs)]

end Slots
end Kpz.Yangian.Corrected.Symmetric
