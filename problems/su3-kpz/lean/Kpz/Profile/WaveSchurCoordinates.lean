module

public import Kpz.Profile.WaveSchurGrowth

/-!
# Compact bounds for the real Schur coordinates
-/

@[expose] public section

noncomputable section

open Real Set

namespace Kpz.Profile.Schur.Axis

variable {b : ℝ → ℕ → ℝ} {L R : ℝ} {s : Set ℝ}

lemma growth_exp (R : ℝ) :
    Growth (Ioo (-R) R) (fun _ t => exp t) ∧ Growth (Ioo (-R) R) (fun _ t => (exp t)⁻¹) := by
  have he (t : ℝ) (ht : t ≤ R) : |exp t| ≤ exp R := by
    rw [abs_of_pos (exp_pos t)]
    exact exp_le_exp.mpr ht
  exact ⟨.bounded (exp_pos R).le (fun _ t ht => he t ht.2.le),
    .bounded (exp_pos R).le (fun _ t ht => by
      simpa only [exp_neg] using he (-t) (neg_le.mp ht.1.le))⟩

lemma Growth.row_bound {a d z w X Y : ℕ → ℝ → ℝ} (ha : Growth s a) (hd : Growth s d)
    (hz : Growth s z) (hw : Growth s w) (hx : Growth s X) (hy : Growth s Y) (L : ℝ) :
    Growth s (fun n t => row L n (a n t) (d n t) (z n t) (w n t) (X n t) (Y n t)) :=
  ((((index s).sub ((const s L).mul ((hz.pow 2).add (hw.pow 2)))).add
      (((const s (2*L)).mul ha).mul hd)).mul hx).add
    (((const s (2*L)).mul ((ha.mul (hw.pow 2)).sub hd)).mul hy)

variable (h : ScalarFlow b) (hL : 0 ≤ L) (hR : 0 < R) (c : ℝ)
include h hL

lemma growth_b (s : Set ℝ) : Growth s (fun n _ => b L n) :=
  .bounded zero_le_one (fun n _ _ => h.bounded L hL n)

include hR

lemma growth_coordinates :
    Growth (Ioo (-R) R) (X (b L) L c) ∧ Growth (Ioo (-R) R) (V (b L) L c) := by
  let A := |c| * exp (L*(exp R)^2) * exp R
  let T := (exp R + 1) * exp (2*L)
  have ha : 0 ≤ A := by unfold A; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  suffices hs : ∀ n t, t ∈ Ioo (-R) R →
      |X (b L) L c n t| ≤ A*T^n ∧ |V (b L) L c n t| ≤ A*T^n from
    ⟨⟨A,T,ha,ht,fun n t hx => (hs n t hx).1⟩,⟨A,T,ha,ht,fun n t hx => (hs n t hx).2⟩⟩
  intro n t hx
  have he : (exp t:ℂ) ∈ annulus (exp R) := by
    simp only [annulus,mem_ofPred_eq,← Complex.ofReal_inv,Complex.norm_real,norm_eq_abs,
      ← exp_neg,abs_of_pos (exp_pos _),exp_le_exp]
    exact ⟨hx.2.le,neg_le.mp hx.1.le⟩
  have hs := h.growth hL (one_le_exp hR.le) c he n
  rw [(cast_pair _ _ _ t n).1,(cast_pair _ _ _ t n).2,
    Complex.norm_real,Complex.norm_real,norm_eq_abs,norm_eq_abs] at hs
  exact hs

lemma growth_Y : Growth (Ioo (-R) R) (Y (b L) L c) :=
  (growth_exp R).1.mul (growth_coordinates h hL hR c).2

lemma growth_derivatives :
    Growth (Ioo (-R) R) (fun n => deriv (X (b L) L c n)) ∧
    Growth (Ioo (-R) R) (fun n => deriv (Y (b L) L c n)) := by
  have hx := (growth_coordinates h hL hR c).1
  have hy := growth_Y h hL hR c
  have hb := growth_b h hL (Ioo (-R) R)
  have he := growth_exp R
  have h₁ := hb.row_bound hb.next he.1 he.2 hx hy L
  have h₂ := (hb.row_bound hb.next he.2 he.1 hy hx L).neg
  simp_rw [show ∀ n, deriv (X (b L) L c n) =
    (fun t => row L n (b L n) (b L (n+1)) (exp t) (exp t)⁻¹
      (X (b L) L c n t) (Y (b L) L c n t)) from
        fun n => funext fun t => (spectral h hL c t n).1,
    show ∀ n, deriv (Y (b L) L c n) =
    (fun t => -row L n (b L n) (b L (n+1)) (exp t)⁻¹ (exp t)
      (Y (b L) L c n t) (X (b L) L c n t)) from
        fun n => funext fun t => (spectral h hL c t n).2]
  exact ⟨h₁,h₂⟩

lemma growth_deriv_V : Growth (Ioo (-R) R) (fun n => deriv (V (b L) L c n)) := by
  have hv : (fun n => deriv (V (b L) L c n)) = fun n t =>
      (exp t)⁻¹ * (deriv (Y (b L) L c n) t - Y (b L) L c n t) := by
    funext n t
    rw [(derivative_Y _ _ _ _ n).deriv,add_sub_cancel_left,
        inv_mul_cancel_left₀ (exp_pos t).ne']
  rw [hv]
  exact (growth_exp R).2.mul ((growth_derivatives h hL hR c).2.sub (growth_Y h hL hR c))

end Kpz.Profile.Schur.Axis
