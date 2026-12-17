import Kpz.YangianCorrected.TriplePassage

/-!
# The exact spectral equation for one factor of a fused auxiliary line

The centred shifts of the fundamental factors contribute a constant
evaluation parameter at level one. The common slope is twice the
imaginary multiple of the auxiliary size.
-/

noncomputable section
open Matrix Finset PowerSeries Kpz.Yangian
namespace Kpz.Yangian.Corrected.Fundamental.Braid

attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable {A B : Type} [Ring A] [Ring B] [Algebra ℂ A]
variable {q j : Triple A} {M : ℕ → Block A} {s : ℕ}

def slope (s : ℕ) : ℂ := 2 * ((s:ℂ)*Complex.I)

lemma slope_ne (hs : 0 < s) : slope s ≠ 0 := by
  have he : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp [slope,he]

lemma slope_distinct {t : ℕ} (ht : s ≠ t) : slope s ≠ slope t := by
  simp [slope,ht]

omit [Algebra ℂ A] in
lemma Sends.map {T L U V : Triple A} {P : PowerSeries A}
    (h : Sends T L U V P) (f : A →+* B) :
    Sends (f ∘ T) (f ∘ L) (f ∘ U) (f ∘ V) (PowerSeries.map f P) where
  unit := by rw [coeff_map,h.unit,map_one]
  stable i := by
    simpa only [PowerSeries.map_C,Function.comp_apply] using (h.stable i).map (PowerSeries.map f)
  swap i := by
    simpa only [pencil,Function.comp_apply,map_add,map_mul,PowerSeries.map_C,
      PowerSeries.map_X] using congrArg (PowerSeries.map f) (h.swap i)

lemma C_scaled (c : ℂ) (a : A) : C (c • a) = c • C a := by
  ext n
  simp only [coeff_C,coeff_smul]
  split <;> simp

lemma pole_pencil (s : ℕ) (c : ℂ) (x b : A) :
    pencil (slope s • x) (((-2:ℂ)*c) • x + b) =
      2*pole s c*C x + X*C b := by
  rw [pencil,map_add,C_scaled,C_scaled,mul_add,mul_smul_comm,slope,two_mul,pole,
    add_smul,neg_mul,two_mul,neg_smul,add_smul,two_mul]
  simp only [add_mul,sub_mul,smul_mul_assoc,one_mul]
  abel

lemma pole_move (s : ℕ) (c : ℂ) (x b d : A) (P Q : PowerSeries A)
    (he : C x * Q + C b * P = Q * C x + P * C d)
    (ht : X * Q = 2*pole s c*(P-1)) :
    pencil (slope s • x) (((-2:ℂ)*c) • x + b) * P =
      P * pencil (slope s • x) (((-2:ℂ)*c) • x + d) := by
  have hx (a : PowerSeries A) : X*a = a*X := X_mul
  have hv := congrArg (X * ·) he
  rw [mul_add,mul_add,← mul_assoc X (C x),hx (C x),mul_assoc (C x),← mul_assoc X Q,
    ← mul_assoc X P,hx P,mul_assoc P X,ht] at hv
  rw [pole_pencil,pole_pencil]
  linear_combination (norm := noncomm_ring)
    hv + 2 * pole_central s c (C x) * (P-1) + 2 * pole_central s c P * C x

theorem doublet_sends (hm : Solution q j M) (hs : 0 < s) (c : ℂ) :
    Sends (total q) (slope s • T) (((-2:ℂ)*c) • T + plus q j)
      (((-2:ℂ)*c) • T + minus q j) (substitute s c M) where
  unit := by rw [substitute_zero,hm.base]
  stable i := substitute_relation
    (fun n => sub_eq_zero.mp (hm.invariant n i)) _ _
  swap i := by
    have he : (fun n => T i * tail M n + plus q j i * M n) =
        (fun n => tail M n * T i + M n * minus q j i) := by
      funext n
      have h := congrFun (hm.intertwines (n+1)) i
      simp only [error,solved,applyPair,lag,Pi.add_apply,Pi.zero_apply] at h
      simp only [tail]
      linear_combination (norm := abel) h
    have hh := congrArg (substitute s c) he
    rw [substitute_add,substitute_left,substitute_left,substitute_add,substitute_right,
      substitute_right] at hh
    apply pole_move s c (T i) _ _ _ _ hh
    rw [substitute_tail hs,hm.base,map_one]

end Kpz.Yangian.Corrected.Fundamental.Braid

