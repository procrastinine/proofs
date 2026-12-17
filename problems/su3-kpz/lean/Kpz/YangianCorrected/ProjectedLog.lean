import Kpz.YangianCorrected.SubstitutionLog
import Kpz.YangianCorrected.SlotCompression

/-!
# A logarithm of a product after compression

When the projected first coefficients commute in pairs, their
commutators disappear from the second logarithmic coefficient.
No commutativity before projection is needed.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Conjugation
open PowerSeries Finset

variable {ι B D : Type*} [Ring B] [Ring D] {f : ι → PowerSeries B}

lemma product_base (hb : ∀ i, coeff 0 (f i) = 1) (l : List ι) :
    coeff 0 (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [hb,ih]

lemma product_one (hb : ∀ i, coeff 0 (f i) = 1) (l : List ι) :
    coeff 1 (l.map f).prod = (l.map fun i => coeff 1 (f i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      List.map_cons,List.sum_cons]
    simp [sum_range_succ,hb,product_base hb,ih,add_comm]

lemma second_mul {P Q : PowerSeries B} (hp : coeff 0 P = 1) (hq : coeff 0 Q = 1) :
    secondLog (P*Q) = secondLog P + secondLog Q +
      (coeff 1 P * coeff 1 Q - coeff 1 Q * coeff 1 P) := by
  simp only [secondLog,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    range_zero,Finset.sum_empty,zero_add,Nat.reduceSub,hp,hq,one_mul,mul_one]
  noncomm_ring

variable [Algebra ℂ B] [Algebra ℂ D] {κ : B →ₗ[ℂ] D}

lemma product_log (hb : ∀ i, coeff 0 (f i) = 1)
    (hc : ∀ i j, κ (coeff 1 (f i) * coeff 1 (f j)) =
      κ (coeff 1 (f j) * coeff 1 (f i))) (l : List ι) :
    κ (secondLog (l.map f).prod) = (l.map fun i => κ (secondLog (f i))).sum := by
  induction l with
  | nil => simp [secondLog]
  | cons i l ih =>
    have he : κ (coeff 1 (f i) * coeff 1 (l.map f).prod) =
        κ (coeff 1 (l.map f).prod * coeff 1 (f i)) := by
      rw [product_one hb]
      clear ih
      induction l with
      | nil => simp
      | cons j l ih =>
        rw [List.map_cons,List.sum_cons,mul_add,add_mul,map_add,map_add,ih,hc i j]
    rw [List.map_cons,List.prod_cons,second_mul (hb i) (product_base hb _),
      map_add,map_sub,he,sub_self,add_zero,map_add,ih,List.map_cons,List.sum_cons]

end Kpz.Yangian.Corrected.Conjugation

namespace Kpz.Yangian.Corrected.Symmetric
open PowerSeries Conjugation

variable {B D : Type*} [Ring B] [Algebra ℂ B] [Ring D] [Algebra ℂ D]
    {κ : B →ₗ[ℂ] D} {E : B}

lemma Corner.compress_log (h : Corner κ E) (P : PowerSeries B)
    (hp : C E * (P * C E) = P * C E) :
    secondLog (compress κ P) = κ (secondLog P) := by
  have he := congrArg (coeff 1) hp
  rw [coeff_C_mul,coeff_mul_C] at he
  have hm : κ (coeff 1 P * coeff 1 P) = κ (coeff 1 P) * κ (coeff 1 P) := by
    calc
      _ = κ (coeff 1 P * (coeff 1 P * E)) := by rw [← mul_assoc,h.right]
      _ = κ (coeff 1 P * (E * (coeff 1 P * E))) := by rw [he]
      _ = _ := by rw [← mul_assoc,← mul_assoc,h.right,h.middle]
  simp only [secondLog,compress,coeff_mk,two_mul,map_sub,map_add,hm]

end Kpz.Yangian.Corrected.Symmetric
