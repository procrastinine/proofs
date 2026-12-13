module

public import Monitored.Force

/-!
# Reciprocal moments of the coverage of a random matching
-/

@[expose] public section
noncomputable section

open Finset Monitored.Bonds

namespace Monitored.Exclusion

variable {E : Type*} [Fintype E] [DecidableEq E] {C : E → E → Prop}
variable {w : E → ℝ} {t : ℝ} {P : Bonds E}

def invHits (C : E → E → Prop) (w : E → ℝ) (t : ℝ) (x : Sample E) :=
  1 / (1 + t * hits C w x)

omit [DecidableEq E] in
theorem denom (hw : ∀ f, 0 ≤ w f) (ht : 0 ≤ t) (x : Sample E) :
    0 < 1 + t * hits C w x := by
  have h := hits_nonneg (C := C) hw x
  positivity

omit [DecidableEq E] in
theorem invHits_nonneg (hw : ∀ f, 0 ≤ w f) (ht : 0 ≤ t) (x : Sample E) :
    0 ≤ invHits C w t x :=
  (div_pos one_pos (denom hw ht x)).le

theorem force_ratio (hc : Conflicts C) (hw : ∀ f, 0 ≤ w f) (hw' : ∀ f, w f ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (x : Sample E) (e : E) :
    invHits C w t x ≤ 2 * invHits C w t (force C e x) +
      2 * (cost C x e * invHits C w t (force C e x)) := by
  rw [← mul_assoc,← add_mul, invHits,invHits,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (denom hw ht _) (denom hw ht _)]
  have hb := mul_le_mul_of_nonneg_left (forced_hits hc hw hw' x e) ht
  have hx := mul_nonneg ht (hits_nonneg (C := C) hw x)
  have hk := cost_nonneg (C := C) x e
  linarith only [hb,hx,mul_nonneg hx hk,mul_le_of_le_one_left hk ht',ht']

theorem weighted_hit (hc : Conflicts C) (hw : ∀ f, 0 ≤ w f) (hw' : ∀ f, w f ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (e : E) (hl : loadAt P C e ≤ 1/2) :
    P.p e * P.avg (invHits C w t) ≤
      6 * P.avg (fun x => active C x e * invHits C w t x) := by
  have h := P.avg_mono fun x => force_ratio hc hw hw' ht ht' x e
  rw [P.avg_add,P.avg_const_mul,P.avg_const_mul,cost_away] at h
  rw [conditional P (hc.refl e)]
  have hs := P.avg_nonneg (fun x => invHits_nonneg hw ht (force C e x) (C := C))
  have hu : P.avg (invHits C w t) ≤ 3 * P.avg (fun x => invHits C w t (force C e x)) := by
    linarith only [h,mul_le_mul_of_nonneg_right hl hs]
  linarith only [mul_le_mul_of_nonneg_left hu (P.nonneg e),
    mul_le_mul_of_nonneg_right (active_ge P e hl) hs]

/-- The same proposals work simultaneously for all bounded fractional weights. -/
theorem reciprocal (hc : Conflicts C) (hl : ∀ e, loadAt P C e ≤ 1/2)
    (hw : ∀ f, 0 ≤ w f) (hw' : ∀ f, w f ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    P.avg (invHits C w t) ≤ 6 / (1 + t * ∑ e, w e * P.p e) := by
  let g := invHits C w t
  have h (e : E) : w e * P.p e * P.avg g ≤
      6 * P.avg (fun x => w e * active C x e * g x) := by
    simp only [mul_assoc,P.avg_const_mul]
    rw [mul_left_comm (6:ℝ)]
    exact mul_le_mul_of_nonneg_left (weighted_hit hc hw hw' ht ht' e (hl e)) (hw e)
  have ha : (∑ e, w e * P.p e) * P.avg g ≤ 6 * P.avg (fun x => hits C w x * g x) := by
    simp only [hits,sum_mul, P.avg_sum,mul_sum]
    exact sum_le_sum fun i _ => h i
  have hi : t * P.avg (fun x => hits C w x * g x) = 1 - P.avg g := by
    have he : ∀ x, t * (hits C w x * g x) = 1 - g x := by
      intro x
      have hu := (denom (C := C) hw ht x).ne'
      unfold g invHits
      field_simp
      ring
    rw [← P.avg_const_mul]
    simp only [he,P.avg_sub,P.avg_const]
  have hn : 0 ≤ ∑ e, w e * P.p e :=
    sum_nonneg fun e _ => mul_nonneg (hw _) (P.nonneg e)
  apply (le_div_iff₀ (by positivity : 0 < 1 + t * ∑ e, w e * P.p e)).mpr
  change P.avg g * _ ≤ _
  have hr : 0 ≤ P.avg g := P.avg_nonneg (invHits_nonneg hw ht)
  linarith only [hi,hr,mul_le_mul_of_nonneg_left ha ht]

end Monitored.Exclusion
