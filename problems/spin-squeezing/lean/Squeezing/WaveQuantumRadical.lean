module

public import Squeezing.WaveQuantumMesh
public import Squeezing.WaveQuantumCutoff

@[expose] public section

/-!
# Differences of the Holstein–Primakoff coefficient
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


variable {s R x a : ℝ} {m n : ℕ}

def radical (s a x : ℝ) := (1-x/(2*s))^a

theorem base_lower (hs : 0 < s) (hx : x ≤ s) : (1:ℝ)/2 ≤ 1-x/(2*s) := by
  have hh : x/(2*s) ≤ (1:ℝ)/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hx]
  linarith only [hh]

theorem radical_deriv (hs : 0 < s) (hx : x ≤ s) (a : ℝ) :
    HasDerivAt (radical s a) (-(1/(2*s))*a*radical s (a-1) x) x :=
  (((hasDerivAt_id' x).div_const (2*s)).const_sub 1).rpow_const
    (Or.inl (ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (base_lower hs hx))))

theorem radical_mesh (hs : 0 < s) (hx : x+m ≤ s)
    (hl : -(n:ℝ) ≤ a-m) (hu : a-m ≤ 0) (ha : a ≤ n) :
    |mesh m (radical s a) x| ≤ (n/(2*s):ℝ)^m*2^n := by
  induction m generalizing a x with
  | zero =>
    simp only [Nat.cast_zero,sub_zero,add_zero] at hl hu hx
    have ht := base_lower hs hx
    rw [pow_zero,one_mul,mesh,radical,abs_of_nonneg (by positivity)]
    apply (Real.rpow_le_rpow_of_nonpos (by norm_num) ht hu).trans
    apply (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hl).trans
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,←inv_pow]
    norm_num
  | succ m ih =>
    obtain ⟨y,hy,he⟩ := mesh_mean (f:=radical s a)
      (g:=fun z => -(1/(2*s))*a*radical s (a-1) z) (fun _ hz => radical_deriv hs hz a) hx
    rw [he,mesh_mul,abs_mul,pow_succ' _ m,mul_assoc]
    push_cast at hl hu
    refine mul_le_mul ?_ (ih hy (by linarith only [hl]) (by linarith only [hu])
      (by linarith only [ha])) (abs_nonneg _) (by positivity)
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1/(2*s)),div_mul_eq_mul_div,
      one_mul]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [hl,
      (Nat.cast_nonneg m : (0:ℝ) ≤ m)],ha⟩) (by positivity)

theorem radical_half (hs : 0 < s) (hx : x+m ≤ s) (hm : 1 ≤ m) :
    |mesh m (radical s (1/2)) x| ≤ (m/s:ℝ)^m := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply (radical_mesh (n:=m) (a:=1/2) hs hx (by linarith) (by linarith) (by linarith)).trans
  rw [←mul_pow,show (m:ℝ)/(2*s)*2 = m/s by ring]

def defect (s R : ℝ) (i : ℤ) := (s/R)*(Real.sqrt (1-i/(2*s))-1)

theorem defect_bound (hs : 0 < s) (hR : 0 < R) {i : ℤ}
    (hi : |(i:ℝ)| ≤ 8*R) (hx : (i:ℝ) ≤ s) : |defect s R i| ≤ 4 := by
  let u := 1-i/(2*s)
  have hu := (by norm_num : (0:ℝ) ≤ 1/2).trans (base_lower hs hx)
  have hh : |Real.sqrt u-1| ≤ |(i:ℝ)|/(2*s) := by
    apply (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ |Real.sqrt u+1| from
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_abs_self _))).trans
    rw [←abs_mul,show (Real.sqrt u-1)*(Real.sqrt u+1) = u-1 by
      nlinarith only [Real.sq_sqrt hu],show u-1 = -((i:ℝ)/(2*s)) by unfold u; ring,
      abs_neg,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*s)]
  rw [defect,abs_mul,abs_of_nonneg (by positivity : 0 ≤ s/R)]
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ s/R)).trans
  field_simp
  linarith only [hi]

theorem defect_diff (hR : 0 < R) (hsR : R ≤ s) {i : ℤ} (hm : 1 ≤ m)
    (hx : (i:ℝ)+m ≤ s) :
    |diff m (defect s R) i| ≤ (m/R:ℝ)^m := by
  have hs := hR.trans_le hsR
  have he : defect s R = fun j : ℤ => s/R*(radical s (1/2) j-1) := by
    funext j
    rw [defect,radical,Real.sqrt_eq_rpow]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [he,mesh_integral _ (fun y => s/R*(radical s (1/2) y-1)),mesh_mul,
    mesh_sub_const,abs_mul,abs_of_nonneg (by positivity : 0 ≤ s/R)]
  apply (mul_le_mul_of_nonneg_left (radical_half hs hx hm) (by positivity : 0 ≤ s/R)).trans
  rw [pow_succ' _ k,pow_succ' _ k,←mul_assoc,show s/R*(↑(k+1)/s:ℝ)=↑(k+1)/R by field_simp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) hR hsR) _) (by positivity)

end Squeezing.WaveQuantum
