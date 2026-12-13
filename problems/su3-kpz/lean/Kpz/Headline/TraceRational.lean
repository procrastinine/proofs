import Kpz.Headline.TraceTransition
import Kpz.Profile.ScatterUniformCells

/-!
# Explicit bounds on the rectangular Green weights

Rescaling by the sum of the width and the absolute rapidity makes
both denominators uniformly positive. We use the same derivative
scale throughout the products of their reciprocals.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Kpz.Headline.Static.Comparison

open Kpz.Profile.Scatter.Cell

variable {d a : ℕ} {p : Point} {b : ℝ} {C : Cutoff}

def Regular (C : Cutoff) (d : ℕ) : Prop :=
  ∀ x ∈ Icc (1/4:ℝ) 3, Jet 3 1 C.c x (d:ℝ)

lemma regular_smooth (hd : (10:ℝ)^250 ≤ d) : Regular smoothCutoff d := by
  intro x _
  exact (cutoff_bound x).bound zero_le_one
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 74 ≤ 250)).trans hd)

namespace Cell

private def x : Point →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × Direction)
private def z : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × Direction)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × Direction))
private def mesh : Point →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Direction).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Direction)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × Direction)))
private def angle : Point →L[ℝ] Direction :=
  (ContinuousLinearMap.snd ℝ ℝ Direction).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Direction)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × Direction)))
private def u : Point →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp angle
private def v : Point →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp angle

private lemma x_le (r : Point) : ‖x r‖ ≤ ‖r‖ := norm_fst_le r
private lemma z_le (r : Point) : ‖z r‖ ≤ ‖r‖ := (norm_fst_le r.2).trans (norm_snd_le r)
private lemma mesh_le (r : Point) : ‖mesh r‖ ≤ ‖r‖ :=
  (norm_fst_le r.2.2).trans ((norm_snd_le r.2).trans (norm_snd_le r))
private lemma angle_le (r : Point) : ‖angle r‖ ≤ ‖r‖ :=
  (norm_snd_le r.2.2).trans ((norm_snd_le r.2).trans (norm_snd_le r))
private lemma u_le (r : Point) : ‖u r‖ ≤ ‖r‖ := (norm_fst_le (angle r)).trans (angle_le r)
private lemma v_le (r : Point) : ‖v r‖ ≤ ‖r‖ := (norm_snd_le (angle r)).trans (angle_le r)

variable (hp : p ∈ region directions)
include hp

private lemma jx : Jet 3 1 (fun y => y.1) p 3 := by
  have hx : 1/4 ≤ p.1 := hp.1.1
  exact Jet.linear x _ x_le (by change |p.1| ≤ 3; rw [abs_of_pos (by linarith)]; exact hp.1.2)
    (by norm_num)

private lemma jmesh : Jet 3 1 (fun y => y.2.2.1) p 1 := by
  have he : p.2.2.1 ∈ Icc (0:ℝ) (1/4) := hp.2.2.1
  exact Jet.linear mesh _ mesh_le
    (by change |p.2.2.1| ≤ 1; rw [abs_of_nonneg he.1]; linarith [he.2]) le_rfl

private lemma ju : Jet 3 1 (fun y => y.2.2.2.1) p 1 :=
  Jet.linear u _ u_le (abs_le.mpr hp.2.2.2.1.1) le_rfl

private lemma jv : Jet 3 1 (fun y => y.2.2.2.2) p 1 :=
  Jet.linear v _ v_le (by change |p.2.2.2.2| ≤ 1; rw [abs_of_nonneg hp.2.2.2.1.2.1]; exact hp.2.2.2.1.2.2) le_rfl

lemma lower (hb : 0 ≤ b) : 1/256 ≤ scaledDen b p := by
  have hx : 1/4 ≤ p.1 := hp.1.1
  have ha : |p.2.2.2.1|+p.2.2.2.2 = 1 := hp.2.2.2.2
  have h₀ : 0 ≤ p.2.2.1 := hp.2.2.1.1
  unfold scaledDen
  rcases le_total (1/2) p.2.2.2.2 with h|h
  · have hv : 1/8 ≤ p.2.2.2.2 * (p.1+b*p.2.2.1) := by
      have ht := add_le_add_right (mul_nonneg hb h₀) p.1
      exact le_trans (by norm_num) (mul_le_mul h
        (show 1/4 ≤ p.1+b*p.2.2.1 by linarith) (by norm_num) (by linarith))
    nlinarith [sq_nonneg p.2.2.2.1]
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (show 1/2 ≤ |p.2.2.2.1| by linarith) 2
  rw [sq_abs] at ht
  linarith [sq_nonneg (p.2.2.2.2*(p.1+b*p.2.2.1))]

lemma denominator (hd : 1 ≤ (d:ℝ)) (hb : 0 ≤ b) (hb' : b ≤ d) :
    Jet 3 1 (scaledDen b) p (10^6*(d:ℝ)^2) := by
  have h := (jv hp).mul ((jx hp).add ((jmesh hp).scale b))
  have hh := (ju hp).square.add (h.square.scale (4:ℝ)⁻¹)
  simp only [abs_of_nonneg hb,abs_of_pos (by norm_num : (0:ℝ)<4⁻¹)] at hh
  unfold scaledDen
  simp_rw [div_eq_inv_mul]
  refine hh.bound zero_le_one ?_
  have h₂ : (3+b)^2 ≤ (4*(d:ℝ))^2 := by gcongr; linarith
  linarith only [h₂,one_le_pow₀ hd (n:=2)]


variable (hd : (10:ℝ)^250 ≤ d)
include hd

omit hp in
private lemma plenty : (10:ℝ)^8 ≤ d :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 8 ≤ 250)).trans hd

omit hp in
private lemma one : 1 ≤ (d:ℝ) := (by norm_num : (1:ℝ) ≤ 10^8).trans (plenty hd)

lemma recip (hb : 0 ≤ b) (hb' : b ≤ d) :
    Jet 3 ((d:ℝ)^2) (fun y => (scaledDen b y)⁻¹) p (d:ℝ) := by
  refine ((denominator hp (one hd) hb hb').inv (lower hp hb)
    (one_le_pow₀ (one hd)) le_rfl).bound (sq_nonneg _) ?_
  exact Jet.reciprocal_three.trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 68 ≤ 250)).trans hd)

private lemma numerator :
    Jet 3 ((d:ℝ)^2) (fun y => y.1*(y.1+d*y.2.2.1)/(2*π*d)) p ((d:ℝ)^2) := by
  have hh := ((jx hp).mul ((jx hp).add ((jmesh hp).scale d))).scale ((2*π*d)⁻¹)
  have hπ : 1 ≤ 2*π*d := one_le_mul_of_one_le_of_one_le (by linarith [pi_gt_three]) (one hd)
  simp_rw [div_eq_inv_mul]
  refine hh.mono zero_le_one (one_le_pow₀ (one hd)) ?_
  rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hπ)),abs_of_nonneg (Nat.cast_nonneg d)]
  calc
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hπ) (by positivity)
    _ ≤ (d:ℝ)^2 := by nlinarith [plenty hd,one hd]

lemma model_bound (ha : 1 ≤ a) (ha' : a < d) (j : Fin 2) :
    Jet 3 ((d:ℝ)^2) (model d a j) p (16384*(d:ℝ)^5) := by
  have hm : (a:ℝ) + 1 ≤ d := by exact_mod_cast ha'
  have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hP := recip hp hd (b:=a-1) (by linarith) (by linarith)
  have hQ := recip hp hd (b:=a+1) (by positivity) hm
  have ht : Jet 3 ((d:ℝ)^2) (fun y => if j=0 then 1 else
      2*y.2.2.2.1*((scaledDen (a-1) y)⁻¹+(scaledDen (a+1) y)⁻¹)) p (32*d) := by
    by_cases h : j = 0
    · simp only [h, ↓reduceIte]
      exact Jet.const _ _ (sq_nonneg _) (by rw [abs_one]; linarith [one hd])
    simp only [h, ↓reduceIte]
    have hu := ((ju hp).scale 2).mono zero_le_one
      (one_le_pow₀ (one hd) (n:=2)) le_rfl
    refine (hu.mul (hP.add hQ)).bound (sq_nonneg _) ?_
    norm_num
    linarith
  have hh := ((numerator hp hd).mul (hP.mul hQ)).mul ht
  have h : ∀ z A B : ℝ, z/(A*B) = z*(A⁻¹*B⁻¹) := by intros; rw [div_eq_mul_inv,mul_inv]
  unfold model rational
  simp_rw [h] at hh ⊢
  refine hh.bound (sq_nonneg _) ?_
  exact le_of_eq (by ring)

lemma weighted_bound (hc : Regular C d) (ha : 1 ≤ a) (ha' : a < d) (j : Fin 2) :
    Jet 3 ((d:ℝ)^2) (weighted C d a j) p ((d:ℝ)^7) := by
  have hx := Jet.project x x_le (x:=p) (hc p.1 hp.1)
  have hz := Jet.project z z_le (x:=p) (hc p.2.1 hp.2.1)
  have hh := (hx.sub hz).mono zero_le_one (one_le_pow₀ (one hd) (n:=2)) le_rfl
  refine (hh.mul (model_bound hp hd ha ha' j)).bound (sq_nonneg _) ?_
  have h : (262144:ℝ) ≤ d := by linarith [plenty hd]
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg d) 6)]


lemma twice_bound (hc : Regular C d) (ha : 1 ≤ a) (ha' : a < d) (j : Fin 2) :
    Jet 1 ((d:ℝ)^2) (dx (dx (weighted C d a j))) p ((d:ℝ)^11) := by
  have hv : ‖((1,0,0,0,0) : Point)‖ ≤ 1 := by simp [Prod.norm_def]
  have h := (((weighted_bound hp hd hc ha ha' j).2.2 _ hv).2.2 _ hv)
  rw [show (d:ℝ)^7*d^2*d^2 = d^11 by ring] at h
  exact h

end Cell

theorem uniform_bound (hd : (10:ℝ)^250 ≤ d) (hc : Regular C d) :
    UniformBounds C d ((d:ℝ)^14) := by
  have h : 1 ≤ (d:ℝ) := (by norm_num : (1:ℝ) ≤ 10^250).trans hd
  have h' := one_le_pow₀ h (n:=14)
  refine ⟨h', fun a j => ⟨h', fun p hp => ?_,fun p hp => ?_,fun p hp => ?_⟩⟩
  · exact (Cell.weighted_bound hp hd hc (height_pos a) (height_lt a) j).2.1
  · exact (Cell.twice_bound hp hd hc (height_pos a) (height_lt a) j).value.trans
      (pow_le_pow_right₀ h (by decide))
  refine ((Cell.twice_bound hp hd hc (height_pos a) (height_lt a) j).gradient
    (sq_nonneg _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ h (by decide)

end Kpz.Headline.Static.Comparison
