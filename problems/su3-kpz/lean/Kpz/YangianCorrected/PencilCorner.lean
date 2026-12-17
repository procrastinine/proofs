import Kpz.YangianCorrected.StringShift

/-!
# Restriction of a linear pencil to an invariant subspace

Only preservation on the right of the projection is needed. In
particular the internal shifted action may vanish just on that subspace.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}


open Fundamental.Braid
variable {D : Type} [Ring D] [Algebra ℂ D] {κ : B →ₗ[ℂ] D}
variable {E x y : B}

def Holds (E x : B) := E * (x*E) = x*E

namespace Holds
omit [Algebra ℂ B] in
lemma add (h : Holds E x) (k : Holds E y) : Holds E (x+y) := by
  unfold Holds at *
  rw [add_mul,mul_add,h,k]

omit [Algebra ℂ B] in
lemma sub (h : Holds E x) (k : Holds E y) : Holds E (x-y) := by
  unfold Holds at *
  rw [sub_mul,mul_sub,h,k]

lemma smul (h : Holds E x) (z : ℂ) : Holds E (z • x) := by
  unfold Holds at *
  rw [smul_mul_assoc,mul_smul_comm,h]

omit [Algebra ℂ B] in
lemma mul (h : Holds E x) (k : Holds E y) : Holds E (x*y) := by
  unfold Holds at *
  rw [mul_assoc x y,← k,← mul_assoc x,← mul_assoc E,h,mul_assoc x E,k]

omit [Algebra ℂ B] in
lemma coeff (h : Holds E x) : C E * (C x * C E) = C x * C E := by
  rw [← map_mul,← map_mul,h]

omit [Algebra ℂ B] in
lemma affine (h : Holds E x) (k : Holds E y) :
    C E * (pencil x y * C E) = pencil x y * C E := by
  rw [pencil,add_mul,mul_add,h.coeff,mul_assoc X (C y),
    ← mul_assoc (C E) X,← X_mul,mul_assoc X (C E),k.coeff]

lemma crop (h : Holds E y) (hk : Corner κ E) (x : B) :
    κ (x*y) = κ x * κ y := by
  rw [← hk.right (x*y),mul_assoc,← h,← mul_assoc,← mul_assoc,hk.right,hk.middle]

omit [Algebra ℂ B] in
lemma crossed {p r : Triple B} (h : ∀ i, Holds E (p i)) (k : ∀ i, Holds E (r i))
    (i : Axis) : Holds E (twist p r i) := by
  cases i <;> simp only [twist,two_mul] <;> try apply Holds.add
  all_goals exact Holds.sub ((h _).mul (k _)) ((h _).mul (k _))

lemma crop_cross (hk : Corner κ E) {p r : Triple B} (k : ∀ i, Holds E (r i))
    (i : Axis) : κ (twist p r i) = twist (κ ∘ p) (κ ∘ r) i := by
  cases i <;> simp only [twist,two_mul,map_add,map_sub,(k _).crop hk,Function.comp_apply]
end Holds

lemma compress_const (κ : B →ₗ[ℂ] D) (x : B) : compress κ (C x) = C (κ x) := by
  ext n
  simp only [compress,coeff_mk,coeff_C]
  split <;> simp

lemma compress_pencil (κ : B →ₗ[ℂ] D) (x y : B) :
    compress κ (pencil x y) = pencil (κ x) (κ y) := by
  ext n
  cases n with
  | zero => simp [compress,pencil]
  | succ n =>
    simp only [compress,pencil,coeff_mk,map_add,coeff_succ_X_mul,coeff_C]
    simp [apply_ite κ]

theorem restrict_pencil (hk : Corner κ E) {T L U V : Triple B} {P : PowerSeries B}
    (hP : Sends T L U V P) (hp : C E * (P * C E) = P * C E)
    (ht : ∀ i, Holds E (T i)) (hl : ∀ i, Holds E (L i)) (hv : ∀ i, Holds E (V i)) :
    Sends (κ ∘ T) (κ ∘ L) (κ ∘ U) (κ ∘ V) (compress κ P) where
  unit := by rw [compress,coeff_mk,hP.unit,hk.one]
  stable i := by
    have he := congrArg (compress κ) (hP.stable i).eq
    rw [hk.closed _ _ hp,hk.closed _ _ (ht i).coeff,compress_const] at he
    exact he
  swap i := by
    have he := congrArg (compress κ) (hP.swap i)
    rw [hk.closed _ _ hp,hk.closed _ _ ((hl i).affine (hv i)),compress_pencil,
       compress_pencil] at he
    exact he

theorem restrict_zero (hk : Corner κ E) {t k r j : Triple B} {P : PowerSeries B} {u : ℂ}
    (hP : Runs t k r j u P) (hp : C E * (P * C E) = P * C E)
    (ht : ∀ i, Holds E (t i)) (hr : ∀ i, Holds E (r i)) (hj : ∀ i, Holds E (j i))
    (hz : ∀ i, k i * E = 0) :
    Sends (κ ∘ t + κ ∘ r) (u • (κ ∘ t)) (κ ∘ j + twist (κ ∘ t) (κ ∘ r))
      (κ ∘ j - twist (κ ∘ t) (κ ∘ r)) (compress κ P) := by
  have hh := restrict_pencil hk hP hp (fun i => (ht i).add (hr i))
    (fun i => (ht i).smul _) (fun i => Holds.sub
      ((show Holds E (k i) by rw [Holds,hz,mul_zero]).add (hj i)) (Holds.crossed ht hr i))
  have hk₀ (i) : κ (k i) = 0 := by rw [← hk.right,hz,map_zero]
  convert hh using 1 <;> funext i <;>
    simp [Holds.crop_cross hk hr,hk₀]

end Kpz.Yangian.Corrected.Symmetric

