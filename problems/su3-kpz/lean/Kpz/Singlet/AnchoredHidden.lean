import Kpz.Singlet.Anchored
import Kpz.Singlet.HiddenCurrent

/-!
# The anchored generator on the hidden density (lem:anchored, eq:VE)

For the Temperley–Lieb chain `tlB d` and `d ≥ 3`:

* `fib_three`: a vector supported in `(-∞, 1]` whose partial trace onto `(-∞, -2]` vanishes has
  only the three components anchored at `-1, 0, 1`;
* `isGen_aHid`: **`a ∈ D(K(0))` and `K(k) a = i(e^{ik} - 1) ĵ` for every `k`** (lem:anchored),
  by passing to the limit in the approximants `a^{(r)}` of lem:hidden(ii);
* `Kp_aHid`, `Km_aHid`: `K_+ a = i ĵ` and `K_- a = 0`;
* `Kd = K' = i(K_+ - K_-)`: bounded and self-adjoint (`Kp_adjoint`: `K_+^* = K_-`), with
  `‖K(k) - K(0) - k K'‖ ≤ 12 M k²` (`norm_Bk_sub_le`); `Kd_aHid`: `K' a = -ĵ` (eq:VE);
* `kerK0`, `PE`: the kernel of `K(0)` and the orthogonal projection `P = 1_{\{0\}}(K(0))` onto it;
  `VE = P K' P` and `VE_aHid`: `V_E a = -P ĵ` (eq:VE).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Filter Topology Kpz.Setting Kpz.Rows Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

/-! ### Vectors with three anchors -/

lemma comp_eq_zero_of_EL {W : Hs d} {m j : ℤ} (hj : j ≤ m) (h : EL (Set.Iic m) W = 0) :
    comp j W = 0 := by
  refine ext_coef fun w => ?_
  by_cases hw : Anch w
  · rw [comp_apply_pos _ _ hw]
    have hr : Rm j (shW j w) := by rw [rm_shW, sub_self]; exact hw
    have hs : SuppIn (Set.Iic m) (shW j w) := fun x hx => by
      have := hr.2 hx; simp only [Set.mem_Iic] at this ⊢; omega
    have := congrArg (fun u : Hs d => (u : Word d → ℂ) (shW j w)) h
    simp only at this
    rw [EL, cproj_apply_pos _ hs] at this
    rw [this]; rfl
  · rw [comp_mem j W w hw]; rfl

/-- A vector supported in `(-∞, 1]` with `E_{(-∞,-2]} W = 0` has the fibre
`e^{-ik} W^{(-1)} + W^{(0)} + e^{ik} W^{(1)}`. -/
theorem fib_three {W : Hs d} (h1 : W ∈ HL (Set.Iic 1)) (h2 : EL (Set.Iic (-2)) W = 0) (k : ℝ) :
    fib k W = Fibre.ph k (-1) • comp (-1) W + comp 0 W + Fibre.ph k 1 • comp 1 W := by
  unfold fib
  rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) fun j hj => ?_]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Fibre.ph_zero, one_smul, add_assoc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases le_or_gt j (-2) with h | h
    · rw [comp_eq_zero_of_EL h h2, smul_zero]
    · rw [comp_eq_zero h1 (j := j) (by simp only [Set.mem_Iic]; omega), smul_zero]

/-! ### `K(k) a` -/

variable (hd : 3 ≤ d)
include hd

/-- `a` as an element of `𝒦_f`. -/
def aK : Kf d := ⟨aHid, aHid_mem_Kf hd⟩

/-- `ĵ` as an element of `𝒦_f`. -/
def jK : Kf d := ⟨jHat, jHat_mem_Kf hd⟩

/-- The approximant `a^{(r+1)} = σ^{(r+1)}_0 - v` as a local vector of `𝒦_f`. -/
def aRK (r : ℕ) : D0 d :=
  ⟨⟨sigmaR (r + 1) 0 - (vel d : ℂ) • Setting.one, sigmaR_sub_vel_mem_Kf (r + 1)⟩,
    show sigmaR (d := d) (r + 1) 0 - (vel d : ℂ) • Setting.one ∈ Loc d from
      Submodule.sub_mem _ (sigmaR_mem_Loc _ _) (Submodule.smul_mem _ _ one_mem_Loc)⟩

omit hd in
lemma jHid_zero_eq : jHid (d := d) 0 = Sh 1 jHat := by rw [jHat, Sh_Sh_neg]

lemma jHid_neg_one_eq : jHid (d := d) (-1) = jHat := by
  rw [jHat, Sh_jHid hd]; norm_num

/-- `Ka = [h_{-1,0}, σ_0] + [h_{01}, σ_0] = i(j_0 - j_{-1}) = i(𝖲ĵ - ĵ)`. -/
lemma adB_sigma_sum :
    adB (tlB d) (-1) (sigma 0) + adB (tlB d) 0 (sigma 0) =
      Complex.I • Sh 1 (jHat (d := d)) - Complex.I • jHat := by
  have e1 := adB_sigma_succ (d := d) (-1)
  rw [show (-1 : ℤ) + 1 = 0 by norm_num] at e1
  rw [e1, adB_sigma_self hd 0, jHid_zero_eq, jHid_neg_one_eq hd]
  abel

lemma fib_adB_sigma (k : ℝ) :
    Fibre.ph k (-1) • comp (-1) (adB (tlB d) (-1) (sigma 0) + adB (tlB d) 0 (sigma 0)) +
      comp 0 (adB (tlB d) (-1) (sigma 0) + adB (tlB d) 0 (sigma 0)) +
        Fibre.ph k 1 • comp 1 (adB (tlB d) (-1) (sigma 0) + adB (tlB d) 0 (sigma 0)) =
      Complex.I • (Fibre.ph k 1 - 1) • jHat (d := d) := by
  have hj := jHat_mem_Kf (d := d) hd
  rw [adB_sigma_sum hd]
  simp only [comp_sub, comp_smul, comp_Sh, comp_of_Kf hj]
  norm_num
  rw [smul_comm, sub_smul, one_smul, smul_sub]
  abel

lemma tendsto_Tk_aRK (k : ℝ) :
    Tendsto (fun r => (((Tk (tlB d) k (aRK r) : D0 d) : Kf d) : Hs d)) atTop
      (𝓝 (Complex.I • (Fibre.ph k 1 - 1) • jHat (d := d))) := by
  set σR : ℕ → Hs d := fun r => sigmaR (r + 1) 0 with hσR
  have hwin : ∀ r : ℕ, ∀ x : ℤ, x = 0 - r - 2 ∨ x = -1 ∨ x = 0 →
      adB (tlB d) x (σR r) ∈ HL (Iv (-(r : ℤ) - 3) (r + 5)) := by
    intro r x hx
    refine HL_mono (fun y hy => ?_) (adB_mem (tlB d) (sigmaR_mem (r + 1) 0) x)
    simp only [Iv, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_setOf_eq] at hy ⊢
    push_cast at hy ⊢; omega
  have hK : ∀ r : ℕ, (((Tk (tlB d) k (aRK r) : D0 d) : Kf d) : Hs d) =
      fib k (adB (tlB d) (0 - r - 2) (σR r)) +
        (Fibre.ph k (-1) • comp (-1) (adB (tlB d) (-1) (σR r) + adB (tlB d) 0 (σR r)) +
          comp 0 (adB (tlB d) (-1) (σR r) + adB (tlB d) 0 (σR r)) +
            Fibre.ph k 1 • comp 1 (adB (tlB d) (-1) (σR r) + adB (tlB d) 0 (σR r))) := by
    intro r
    rw [Tk_coe]
    show fib k ((tlB d).Kfun (sigmaR (r + 1) 0 - (vel d : ℂ) • Setting.one)) = _
    rw [Kfun_aR, add_assoc]
    have hA := hwin r _ (Or.inl rfl)
    have hW : adB (tlB d) (-1) (σR r) + adB (tlB d) 0 (σR r) ∈ HL (Iv (-(r : ℤ) - 3) (r + 5)) :=
      Submodule.add_mem _ (hwin r _ (Or.inr (Or.inl rfl))) (hwin r _ (Or.inr (Or.inr rfl)))
    rw [fib_add_loc k (mem_Loc_of_mem hA) (adB_mem_H0 _ _ _) (mem_Loc_of_mem hW)
      (Submodule.add_mem _ (adB_mem_H0 _ _ _) (adB_mem_H0 _ _ _))]
    congr 1
    refine fib_three ?_ ?_ k
    · refine Submodule.add_mem _ ?_ ?_ <;>
      · refine HL_mono (fun y hy => ?_) (adB_mem (tlB d) (sigmaR_mem_Iic (d := d) (r + 1) 0) _)
        simp only [Set.mem_union, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        omega
    · rw [map_add, EL_adB_eq_zero (tlB d) (by simp) (by simp),
        EL_adB_eq_zero (tlB d) (by simp) (by simp), add_zero]
  simp_rw [hK]
  rw [← zero_add (Complex.I • (Fibre.ph k 1 - 1) • jHat (d := d))]
  refine Tendsto.add ?_ ?_
  · -- the boundary bond
    refine tendsto_zero_of_sq_le (c := fun r : ℕ => ((r : ℝ) + 5) *
      (4 * (d : ℝ) * ((3 / 2) ^ 3 * (17 / 18) ^ (r + 2)))) ?_ fun r => ?_
    · have h1 := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 17 / 18)
        (by norm_num : (17 / 18 : ℝ) < 1)
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 17 / 18)
        (by norm_num : (17 / 18 : ℝ) < 1)
      have h3 := (h1.add (h2.const_mul 5)).const_mul (4 * (d : ℝ) * ((3 / 2) ^ 3 * (17 / 18) ^ 2))
      simp only [mul_zero, add_zero] at h3
      refine h3.congr fun r => ?_
      ring
    · have hA := hwin r _ (Or.inl rfl)
      have h1 := norm_fib_sq_le k hA (adB_mem_H0 _ _ _)
      have h2 := norm_adB_sigmaR_left_sq_le hd r 0
      push_cast at h1
      calc ‖fib k (adB (tlB d) (0 - r - 2) (σR r))‖ ^ 2
          ≤ ((r : ℝ) + 5) * ‖adB (tlB d) (0 - r - 2) (σR r)‖ ^ 2 := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  · rw [← fib_adB_sigma hd k]
    have hW : Tendsto (fun r => adB (tlB d) (-1) (σR r) + adB (tlB d) 0 (σR r)) atTop
        (𝓝 (adB (tlB d) (-1) (sigma 0) + adB (tlB d) 0 (sigma 0))) := by
      have hs := (tendsto_sigmaR (d := d) hd 0).comp (tendsto_add_atTop_nat 1)
      exact (((adB (tlB d) (-1)).continuous.tendsto _).comp hs).add
        (((adB (tlB d) 0).continuous.tendsto _).comp hs)
    have hc : ∀ j : ℤ, Continuous (comp (d := d) j) := fun j =>
      (PK (d := d)).continuous.comp (Sh (-j)).continuous
    exact ((((hc (-1)).tendsto _).comp hW).const_smul _ |>.add (((hc 0).tendsto _).comp hW)).add
      ((((hc 1).tendsto _).comp hW).const_smul _)

/-- **lem:anchored for the hidden density**: `a ∈ D(K(k))` and `K(k) a = i(e^{ik} - 1) ĵ` for
every `k`; in particular `K(0) a = 0`. -/
theorem isGen_aHid (k : ℝ) :
    IsGen (fun t => (tlB d).Uf t k) (aK hd) (Complex.I • (Fibre.ph k 1 - 1) • jK hd) := by
  refine IsGen.of_tendsto ((tlB d).uGroup_Uf k) (dense_dom_Uf (tlB d) k)
    (fun r => isGen_Tk (tlB d) k (aRK r)) ?_ ?_
  · rw [tendsto_subtype_rng]
    exact (tendsto_aR hd).comp (tendsto_add_atTop_nat 1)
  · rw [tendsto_subtype_rng]
    exact tendsto_Tk_aRK hd k

/-! ### `K_± a`, `K' a` and `V_E a` (eq:VE) -/

lemma EL_Iic_jHid (l : ℤ) : EL (Set.Iic l) (jHid (d := d) l) = 0 := by
  have h := EL_jHid hd l
  have hs : Set.Iic l ∩ {y | y ≠ l + 1} = Set.Iic l := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_setOf_eq]; omega
  rw [← hs, ← EL_EL_inter, h, map_zero]

lemma adB_aHid (x : ℤ) : adB (tlB d) x aHid = adB (tlB d) x (sigma 0) := by
  rw [aHid, aDen, map_sub, map_smul, adB_one, smul_zero, sub_zero]

/-- `K_+ a = i ĵ`. -/
theorem Kp_aHid : Kp (tlB d) (aK hd) = Complex.I • jK hd := by
  apply Subtype.ext
  rw [Kp_apply, KpH_apply]
  show Sh (-1) (adB (tlB d) 0 aHid - EL (Set.Iic 0) (adB (tlB d) 0 aHid)) = Complex.I • jHat
  rw [adB_aHid hd, adB_sigma_self hd 0, map_smul, EL_Iic_jHid hd 0, smul_zero, sub_zero,
    LinearIsometryEquiv.map_smul, jHat]

/-- `K_- a = 0`. -/
theorem Km_aHid : Km (tlB d) (aK hd) = 0 := by
  apply Subtype.ext
  rw [Km_apply, KmH_apply]
  show Sh 1 (EL (Set.Iic (-1)) (adB (tlB d) (-1) aHid)) = 0
  have e1 := adB_sigma_succ (d := d) (-1)
  rw [show (-1 : ℤ) + 1 = 0 by norm_num] at e1
  rw [adB_aHid hd, e1, map_neg, map_smul, EL_Iic_jHid hd (-1), smul_zero, neg_zero, map_zero]

/-- **eq:VE**: `K' a = -ĵ`. -/
theorem Kd_aHid : Kd (tlB d) (aK hd) = -jK hd := by
  rw [Kd, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, Kp_aHid hd, Km_aHid hd,
    sub_zero, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- `a ∈ Ran P`: `K(0) a = 0`. -/
theorem aK_mem_kerK0 : aK hd ∈ kerK0 (tlB d) := by
  rw [mem_kerK0_iff]
  have h := isGen_aHid hd 0
  rwa [ph_zero_left, sub_self, zero_smul, smul_zero] at h

/-- **eq:VE**: `V_E a = -P ĵ`. -/
theorem VE_aHid : VE (tlB d) (aK hd) = -PE (tlB d) (jK hd) := by
  have hP : PE (tlB d) (aK hd) = aK hd :=
    Submodule.starProjection_eq_self_iff.2 (aK_mem_kerK0 hd)
  rw [VE, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP, Kd_aHid hd, map_neg]

end Kpz.Singlet
