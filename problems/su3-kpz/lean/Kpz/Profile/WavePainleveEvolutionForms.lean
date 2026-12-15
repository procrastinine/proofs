module

public import Kpz.Profile.WavePainleveEvolutionChain
public import Kpz.Profile.WavePainleveFlux

/-!
# The two quadratic forms of the signed Schur column

When the tilt changes sign, the two entries exchange places. Their
squared norm remains unchanged, whereas the difference of the squares
is odd. Both extend continuously across the origin because the two
entries agree there.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Kpz.Profile.Painleve.Evolution

open Schur

variable (T : Tilt) (y s : ℝ)

def C (y s : ℝ) := T.X |y| s ^ 2 + T.Y |y| s ^ 2

def D (y s : ℝ) := (psi T y s).1 ^ 2 - (psi T y s).2 ^ 2

def R (y s : ℝ) := T.q s * D T y s

lemma D_nonneg_tilt {y : ℝ} (hy : 0 ≤ y) (s : ℝ) :
    D T y s = T.X y s ^ 2 - T.Y y s ^ 2 := by simp [D,psi,hy]

lemma D_neg_tilt {y : ℝ} (hy : y < 0) (s : ℝ) :
    D T y s = -(T.X (-y) s ^ 2 - T.Y (-y) s ^ 2) := by
  simp [D,psi,not_le.mpr hy]

lemma R_nonneg_tilt {y : ℝ} (hy : 0 ≤ y) (s : ℝ) :
    R T y s = T.R y s := by rw [R,D_nonneg_tilt T hy,Tilt.R]

lemma R_neg_tilt {y : ℝ} (hy : y < 0) (s : ℝ) :
    R T y s = -T.R (-y) s := by rw [R,D_neg_tilt T hy,Tilt.R,mul_neg]

lemma product_difference :
    C T y s ^ 2 - D T y s ^ 2 = 4*T.P |y| s ^ 2 := by
  rw [C,Tilt.P]
  rcases le_or_gt 0 y with h|h
  · rw [abs_of_nonneg h,D_nonneg_tilt T h]
    ring
  rw [abs_of_neg h,D_neg_tilt T h]
  ring

lemma scaled_difference :
    |y| * (T.X |y| s ^ 2 - T.Y |y| s ^ 2) = y * D T y s := by
  rcases le_or_gt 0 y with h|h
  · rw [abs_of_nonneg h,D_nonneg_tilt T h]
  rw [abs_of_neg h,D_neg_tilt T h,neg_mul,mul_neg]

lemma P_joint : Continuous (fun w : ℝ × ℝ => T.P |w.1| w.2) := by
  refine continuous_of_increasing (f:=fun y => T.P |y|) ?_ ?_ ?_
  · exact fun y => continuous_iff_continuousAt.mpr
      (fun s => ((T.pair (abs_nonneg y)).product s).continuousAt)
  · exact fun s => ((T.continuous_X s).mul (T.continuous_Y s)).comp_continuous
      continuous_abs abs_nonneg
  intro y a b h
  exact growing (f:=T.P |y|) h fun z _ => ⟨_,(T.pair (abs_nonneg y)).product z,
    mul_nonneg (T.scalar.positive z).le (by positivity)⟩

lemma X_joint : Continuous (fun w : ℝ × ℝ => T.X |w.1| w.2) := by
  refine continuous_of_increasing (f:=fun y => T.X |y|) ?_ ?_ ?_
  · exact fun y => continuous_iff_continuousAt.mpr
      (fun s => ((T.pair (abs_nonneg y)).first s).continuousAt)
  · exact fun s => (T.continuous_X s).comp_continuous continuous_abs abs_nonneg
  intro y a b h
  apply growing (f:=T.X |y|) h
  intro z _
  have hp := T.pair (abs_nonneg y)
  exact ⟨_,hp.first z,add_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (hp.left z))
    (by norm_num)) (mul_nonneg (T.scalar.positive z).le (hp.right z))⟩

lemma Y_joint : Continuous (fun w : ℝ × ℝ => T.Y |w.1| w.2) := by
  have hn (w : ℝ × ℝ) : T.X |w.1| w.2 ≠ 0 := by
    have h := T.pair (abs_nonneg w.1)
    exact (pos_of_mul_pos_left (h.product_pos T.scalar w.2) (h.right w.2)).ne'
  refine ((P_joint T).div (X_joint T) hn).congr ?_
  exact fun w => mul_div_cancel_left₀ _ (hn w)

lemma D_joint : Continuous (Function.uncurry (D T)) := by
  let d := fun w : ℝ × ℝ => T.X |w.1| w.2 ^ 2 - T.Y |w.1| w.2 ^ 2
  have h : Continuous d := ((X_joint T).pow 2).sub ((Y_joint T).pow 2)
  have hc : Continuous (fun w : ℝ × ℝ => if 0 ≤ w.1 then d w else -d w) := by
    refine continuous_if_le continuous_const continuous_fst h.continuousOn h.neg.continuousOn ?_
    rintro ⟨y,s⟩ hy
    change (0:ℝ) = y at hy
    subst y
    simp [d,T.cap_zero]
  apply hc.congr
  rintro ⟨y,s⟩
  change (if 0 ≤ y then d (y,s) else -d (y,s)) = D T y s
  split
  · rename_i hy
    simp only [d,abs_of_nonneg hy,D_nonneg_tilt T hy]
  rename_i hy
  simp only [d,abs_of_neg (lt_of_not_ge hy),D_neg_tilt T (lt_of_not_ge hy)]

lemma p_joint : Continuous (fun w : ℝ × ℝ => T.p |w.1| w.2) := by
  have hq : Continuous T.q :=
    continuous_iff_continuousAt.mpr (fun s => (T.scalar.first s).continuousAt)
  exact (hq.comp continuous_snd).mul (((X_joint T).pow 2).add ((Y_joint T).pow 2))

lemma primitive_eq :
    T.G |y| s = (s-y^2+2*T.q s^2)*T.P |y| s - T.v s*C T y s + y*R T y s := by
  rw [Tilt.G,Tilt.R,sq_abs,R,C]
  linear_combination T.q s * scaled_difference T y s

end Kpz.Profile.Painleve.Evolution
