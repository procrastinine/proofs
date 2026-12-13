module

public import Kpz.Profile.WavePhaseWord
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Star.Module

/-!
# The two residues of a change of spectral parameter

The image of a line is computed before taking the limit. Its normalized
projection gives both residues, and each formula displays the vanishing
factor at coincident parameters. Here `height w` denotes twice the
imaginary part multiplied by `i`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

variable {F : Type*} [Ring F] [Algebra ℂ F]

def height (w : ℂ) := w - conj w

lemma height_eq (w : ℂ) : height w = Complex.I * (2*w.im : ℝ) := by
  apply Complex.ext <;> simp [height]
  ring

def forward (w v : ℂ) (P : F) := 1 - (height w/(v-conj w)) • P
def reverse (w v : ℂ) (P : F) := 1 + (height w/(v-w)) • P

theorem factor_inverse {w v : ℂ} {P : F} (hp : P*P=P) (hv : v ≠ w) (hv' : v ≠ conj w) :
    forward w v P * reverse w v P = 1 ∧ reverse w v P * forward w v P = 1 := by
  have hd := sub_ne_zero.mpr hv
  have hd' := sub_ne_zero.mpr hv'
  have he : height w/(v-w) - height w/(v-conj w) =
      height w/(v-conj w)*(height w/(v-w)) := by
    unfold height
    field_simp
    ring
  simp only [forward,reverse,mul_add,add_mul,mul_sub,sub_mul,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm,hp,smul_add,smul_sub,smul_smul]
  rw [mul_comm (height w/(v-w)) (height w/(v-conj w)),← he,sub_smul]
  constructor <;> abel

def mass (w z c : ℂ) := (z-w)*conj (z-w) - height w*height z*c

def imageMatrix (w z : ℂ) (E : F) := conj (z-w) • (1:F) + height z • E

def numerator (w z c : ℂ) (E Q : F) :=
  ((z-w)*conj (z-w)) • Q + (height z*(z-w)) • (E*Q) -
    (height z*conj (z-w)) • (Q*E) - (height z^2*c) • E

def imageLine (w z c : ℂ) (E Q : F) := (mass w z c)⁻¹ • numerator w z c E Q

def conjugator (w z c v : ℂ) (E Q : F) :=
  reverse w v (imageLine w z c E Q) * forward z v E

def residueA (w z c : ℂ) (E Q : F) :=
  ((height w*(z-w)*conj (z-w))/mass w z c) • Q +
    ((height w*height z*(z-w))/mass w z c) • (E*Q)

def residueC (w z c : ℂ) (E Q : F) :=
  ((-height z*(z-w)*conj (z-w))/mass w z c) • E -
    ((height w*height z*conj (z-w))/mass w z c) • (Q*E)

section Projection
variable [StarRing F] [StarModule ℂ F] {E Q : F} {w z c : ℂ}

lemma image_adjoint (hE : IsSelfAdjoint E) :
    star (imageMatrix w z E) = (z-w) • (1:F) - height z • E := by
  rw [imageMatrix,star_add,star_smul,star_smul,hE.star_eq,star_one]
  simp only [Complex.star_def,height,map_sub,starRingEnd_self_apply]
  module

lemma image_numerator (hE : IsSelfAdjoint E) (he : E*Q*E = c • E) :
    imageMatrix w z E * Q * star (imageMatrix w z E) = numerator w z c E Q := by
  rw [image_adjoint hE,imageMatrix,numerator]
  simp only [add_mul,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,he]
  module

lemma image_square (hE : IsSelfAdjoint E) (he : E*E=E) :
    star (imageMatrix w z E) * imageMatrix w z E =
      ((z-w)*conj (z-w)) • (1:F) - (height w*height z) • E := by
  rw [image_adjoint hE,imageMatrix,height,height]
  simp only [mul_add,sub_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,he,map_sub]
  module

lemma image_self (hE : IsSelfAdjoint E) (hQ : IsSelfAdjoint Q) (he : E*Q*E = c • E)
    (hc : conj c = c) : IsSelfAdjoint (imageLine w z c E Q) := by
  have hm : star (mass w z c) = mass w z c := by
    simp only [Complex.star_def,mass,height,map_sub,map_mul,starRingEnd_self_apply,hc]
    ring
  rw [IsSelfAdjoint,imageLine,← image_numerator hE he,star_smul,star_inv₀,hm,
    star_mul,star_mul,star_star,hQ.star_eq,mul_assoc]

theorem image_idempotent (hE : IsSelfAdjoint E) (he : E*E=E) (hq : Q*Q=Q)
    (het : E*Q*E = c • E) (hqt : Q*E*Q = c • Q) (hm : mass w z c ≠ 0) :
    imageLine w z c E Q * imageLine w z c E Q = imageLine w z c E Q := by
  have hh : Q * (star (imageMatrix w z E) * imageMatrix w z E) * Q = mass w z c • Q := by
    rw [image_square hE he,mul_sub,sub_mul,mul_smul_comm,mul_smul_comm,mul_one,
      smul_mul_assoc,smul_mul_assoc,hq,hqt,mass]
    module
  let T := imageMatrix w z E
  have hn : T*Q*star T*(T*Q*star T) = mass w z c • (T*Q*star T) := by
    calc
      _ = T * (Q * (star T * T) * Q) * star T := by simp only [mul_assoc]
      _ = _ := by rw [hh,mul_smul_comm,smul_mul_assoc]
  rw [imageLine,← image_numerator hE het,smul_mul_assoc,mul_smul_comm,hn,
    smul_smul,smul_smul]
  rw [show (mass w z c)⁻¹ * (mass w z c)⁻¹ * mass w z c = (mass w z c)⁻¹ by field_simp]

end Projection

private def mixedLine (w z c : ℂ) (E Q : F) :=
  (mass w z c)⁻¹ • (conj (z-w) • (Q*E) + (height z*c) • E)

variable {w z c v : ℂ} {E Q : F}

private lemma image_mixed (he : E*E = E) (ht : E*Q*E = c • E) (w z : ℂ) :
    imageLine w z c E Q * E = (conj z - w) • mixedLine w z c E Q := by
  rw [imageLine,numerator,mixedLine]
  simp only [smul_mul_assoc,add_mul,sub_mul,ht,mul_assoc Q E E,he]
  unfold height
  module

private lemma residueA_eq (w z c : ℂ) (E Q : F) :
    residueA w z c E Q =
      height w • (imageLine w z c E Q + height z • mixedLine w z c E Q) := by
  simp only [residueA,imageLine,numerator,mixedLine,div_eq_mul_inv]
  module

private lemma residueC_eq (hm : mass w z c ≠ 0) (E Q : F) :
    residueC w z c E Q = height z • (-(height w • mixedLine w z c E Q) - E) := by
  have he : E = (mass w z c)⁻¹ • (mass w z c • E) := by
    rw [smul_smul,inv_mul_cancel₀ hm,one_smul]
  calc
    _ = height z • (-(height w • mixedLine w z c E Q) - (mass w z c)⁻¹ • (mass w z c • E)) := by
      simp only [residueC,mixedLine,div_eq_mul_inv,mass]
      module
    _ = _ := by rw [← he]

theorem residue_sum (hm : mass w z c ≠ 0) (E Q : F) :
    residueA w z c E Q + residueC w z c E Q =
      height w • imageLine w z c E Q - height z • E := by
  rw [residueA_eq,residueC_eq hm]
  module

theorem residues (he : E*E = E) (ht : E*Q*E = c • E) (hm : mass w z c ≠ 0)
    (hv : v ≠ w) (hv' : v ≠ conj z) :
    conjugator w z c v E Q =
      1 + (v-w)⁻¹ • residueA w z c E Q + (v-conj z)⁻¹ • residueC w z c E Q := by
  have hd := sub_ne_zero.mpr hv
  have hd' := sub_ne_zero.mpr hv'
  have hs : (height w/(v-w))*(height z/(v-conj z))*(conj z-w) =
      height w*height z*((v-conj z)⁻¹ - (v-w)⁻¹) := by
    field_simp
    ring
  rw [conjugator,reverse,forward,residueA_eq,residueC_eq hm,add_mul,one_mul,mul_sub,mul_one,
    smul_mul_assoc,mul_smul_comm,image_mixed he ht,smul_smul,smul_smul,hs]
  simp only [div_eq_mul_inv]
  module

end Kpz.Profile.PhaseWord
