import Kpz.ThermalPressure.KernelCross
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Pairs of rows off the real axis

A pair of rows at conjugate rapidities is unitary for real displacements.
Its poles are on one side of the real axis, at a distance bounded below, and
their number is bounded by the physical spin alone. Clearing the poles by
factors of modulus one and using the maximum principle bounds the pair on a
strip, with a constant that does not depend on the registers or on the
rapidity. The end terms of the pair on a cell are therefore bounded as well.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℂ → E} {M : ℝ}

/-- The maximum principle in a half plane, for bounded functions. -/
lemma upper_max (hd : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z)
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ M) {c : ℝ} (hr : ∀ x : ℝ, ‖G x‖ ≤ c) {z : ℂ}
    (hz : 0 ≤ z.im) : ‖G z‖ ≤ c := by
  let F (w : ℂ) := G (Complex.I * w)
  have hi (w : ℂ) : (Complex.I * w).im = w.re := by simp
  have hF : DiffContOnCl ℂ F {w | 0 < w.re} := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_setOfPred_lt_re]
    intro w hw
    have hG : DifferentiableAt ℂ G (Complex.I * w) := hd _ (by rw [hi]; exact hw)
    have hI : DifferentiableAt ℂ (fun w => Complex.I * w) w :=
      (differentiableAt_const _).mul differentiableAt_id
    exact (DifferentiableAt.comp w hG hI).differentiableWithinAt
  have hF' (w : ℂ) (hw : 0 ≤ w.re) : ‖F w‖ ≤ M := hb _ (by rw [hi]; exact hw)
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real (C:=c) hF
    ⟨1,by norm_num,0,?_⟩ ?_ (fun x => ?_) (z:=-Complex.I*z) (by simpa using hz)
  · have he : Complex.I * (-Complex.I * z) = z := by linear_combination (-z) * Complex.I_mul_I
    rwa [show F (-Complex.I*z) = G z from congrArg G he] at h
  · refine Asymptotics.IsBigO.of_bound M ?_
    refine Filter.eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    simpa using hF' w (le_of_lt hw)
  · refine ⟨M,Filter.eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact hF' x (by simpa using hx)
  · have he : Complex.I * (x * Complex.I) = ((-x:ℝ):ℂ) := by
      push_cast; linear_combination (x:ℂ) * Complex.I_mul_I
    change ‖G (Complex.I * (x*Complex.I))‖ ≤ c
    rw [he]
    exact hr _

lemma lower_max (hd : ∀ z : ℂ, z.im ≤ 0 → DifferentiableAt ℂ G z)
    (hb : ∀ z : ℂ, z.im ≤ 0 → ‖G z‖ ≤ M) {c : ℝ} (hr : ∀ x : ℝ, ‖G x‖ ≤ c) {z : ℂ}
    (hz : z.im ≤ 0) : ‖G z‖ ≤ c := by
  have h := upper_max (G:=fun w => G (-w)) (M:=M) (c:=c)
    (fun w hw => (hd (-w) (by simpa using hw)).comp w differentiableAt_id.neg)
    (fun w hw => hb (-w) (by simpa using hw))
    (fun x => by simpa only [← Complex.ofReal_neg] using hr (-x)) (z:=-z) (by simpa using hz)
  simpa using h

end

section Factors
variable {k : ℤ} {z w : ℂ}

lemma tip_im (x : ℝ) : (tip*x).im = x/2 ∧ (tip*x).re = 0 := by
  have : tip * (x:ℂ) = ((x/2:ℝ):ℂ) * Complex.I := by unfold tip; push_cast; ring
  rw [this]; simp

lemma phase_differentiable (hk : 2 ≤ k) (hw : -1 < w.im) :
    DifferentiableAt ℂ (rationalPhase (-(k:ℝ))) w := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn : w - tip * ((-(k:ℝ):ℝ):ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.sub_im,(tip_im _).1,Complex.zero_im] at this
    linarith
  unfold rationalPhase
  exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop) hn

/-- The factor that clears a pole, and the phase after the pole is cleared. -/
def clear (x : ℝ) (z w : ℂ) : ℂ := (z + w - tip*x)/(w + conj z + tip*x)
def cleared (x : ℝ) (z w : ℂ) : ℂ := (z + w + tip*x)/(w + conj z + tip*x)

variable (hk : 2 ≤ k) (hz : z ∈ strip)
include hk hz

lemma clear_den (hw : w.im ≤ 0) : 1/2 ≤ ‖w + conj z + tip*((-(k:ℝ):ℝ):ℂ)‖ := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hz' := abs_lt.mp (show |z.im| < 1/2 from hz)
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.add_im,Complex.add_im,(tip_im _).1,Complex.conj_im,abs_of_neg (by linarith)]
  linarith

lemma clear_differentiable (hw : w.im ≤ 0) :
    DifferentiableAt ℂ (clear (-(k:ℝ)) z) w ∧ DifferentiableAt ℂ (cleared (-(k:ℝ)) z) w := by
  have hn : w + conj z + tip*((-(k:ℝ):ℝ):ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (clear_den hk hz hw))
  constructor
  · unfold clear
    exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop) hn
  · unfold cleared
    exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop) hn

lemma clear_bounded : ∃ M : ℝ, 1 ≤ M ∧ ∀ w : ℂ, w.im ≤ 0 →
    ‖clear (-(k:ℝ)) z w‖ ≤ M ∧ ‖cleared (-(k:ℝ)) z w‖ ≤ M := by
  set q := tip*((-(k:ℝ):ℝ):ℂ) with hq
  obtain ⟨c₁,hc₁⟩ : ∃ c : ℝ, c = ‖z - conj z - 2*q‖ := ⟨_,rfl⟩
  obtain ⟨c₂,hc₂⟩ : ∃ c : ℝ, c = ‖z - conj z‖ := ⟨_,rfl⟩
  have h₁ : 0 ≤ c₁ := hc₁ ▸ norm_nonneg _
  have h₂ : 0 ≤ c₂ := hc₂ ▸ norm_nonneg _
  refine ⟨1 + 2*c₁ + 2*c₂,by linarith,fun w hw => ?_⟩
  have hd := clear_den hk hz hw
  rw [← hq] at hd
  have hb : 0 < ‖w + conj z + q‖ := by linarith
  have e₁ : z + w - q = (w + conj z + q) + (z - conj z - 2*q) := by ring
  have e₂ : z + w + q = (w + conj z + q) + (z - conj z) := by ring
  constructor
  · rw [clear,norm_div,← hq,div_le_iff₀ hb,e₁]
    refine (norm_add_le _ _).trans ?_
    rw [← hc₁]
    nlinarith
  · rw [cleared,norm_div,← hq,div_le_iff₀ hb,e₂]
    refine (norm_add_le _ _).trans ?_
    rw [← hc₂]
    nlinarith

omit hk hz in
lemma clear_real (x y : ℝ) (z : ℂ) (h : (y:ℂ) + conj z + tip*x ≠ 0) : ‖clear x z y‖ = 1 := by
  have he : conj ((y:ℂ) + conj z + tip*x) = z + y - tip*x := by
    have ht : conj (tip*(x:ℂ)) = -(tip*x) := by
      apply Complex.ext
      · rw [Complex.conj_re,Complex.neg_re,(tip_im x).2,neg_zero]
      · rw [Complex.conj_im,Complex.neg_im]
    rw [map_add,map_add,Complex.conj_ofReal,Complex.conj_conj,ht]; ring
  rw [clear,← he,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr h)]

lemma clear_phase (hw : w.im ≤ 0) (hw' : -(1/4) ≤ w.im) :
    rationalPhase (-(k:ℝ)) (z+w) * clear (-(k:ℝ)) z w = cleared (-(k:ℝ)) z w ∧
      1/5 ≤ ‖clear (-(k:ℝ)) z w‖ := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hz' := abs_lt.mp (show |z.im| < 1/2 from hz)
  have hd := clear_den hk hz hw
  set b := w + conj z + tip*((-(k:ℝ):ℝ):ℂ)
  set a := z + w - tip*((-(k:ℝ):ℝ):ℂ)
  have hb : 0 < ‖b‖ := by linarith
  have hai : a.im = z.im + w.im + k/2 := by
    unfold a; rw [Complex.sub_im,Complex.add_im,(tip_im _).1]; ring
  have ha : (z.im + k/2)/2 ≤ ‖a‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [hai]
    refine le_trans ?_ (le_abs_self _)
    linarith
  have ha₀ : 0 < ‖a‖ := by linarith
  constructor
  · rw [rationalPhase,clear,cleared]
    change _/a * (a/b) = _/b
    rw [div_mul_div_cancel₀ (norm_pos_iff.mp ha₀)]
  · rw [clear]
    change 1/5 ≤ ‖a/b‖
    rw [norm_div,le_div_iff₀ hb]
    have he : b = a - Complex.I * ((2*z.im + k:ℝ):ℂ) := by
      apply Complex.ext
      · unfold a b
        simp only [Complex.add_re,Complex.sub_re,Complex.conj_re,(tip_im _).2,Complex.mul_re,
          Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re]
        ring
      · rw [Complex.sub_im,hai]
        unfold b
        simp only [Complex.add_im,Complex.conj_im,(tip_im _).1,Complex.mul_im,
          Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re]
        ring
    have hn : ‖b‖ ≤ ‖a‖ + (2*z.im + k) := by
      rw [he]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith

end Factors

section Weights
variable {J I : Type*} [Fintype I] {C : Coordinates J I} {z w : ℂ}

open Classical in
/-- The factor that clears the pole number `n` on the axis `i`, if it occurs. -/
def clearAt (C : Coordinates J I) (z w : ℂ) (i : I) (n : ℕ) : ℂ :=
  if ∃ j, n < C.pos j i then clear (C.diff i n) z w else 1

/-- The factor that clears all poles. -/
def clearAll (C : Coordinates J I) (t : ℕ) (z w : ℂ) : ℂ := ∏ i, ∏ n ∈ range t, clearAt C z w i n

/-- The weight of a channel after all poles are cleared. -/
def weightAll (C : Coordinates J I) (t : ℕ) (z w : ℂ) (j : J) : ℂ :=
  ∏ i, ∏ n ∈ range t, if n < C.pos j i then cleared (C.diff i n) z w else clearAt C z w i n

variable (hp : Phases C) (hz : z ∈ strip)
include hp hz

omit [Fintype I] in
lemma clearAt_real (x : ℝ) (i : I) (n : ℕ) : ‖clearAt C z x i n‖ = 1 := by
  unfold clearAt
  split_ifs with h
  · obtain ⟨j,hj⟩ := h
    obtain ⟨k,hk,he⟩ := hp j i n hj
    rw [he]
    refine clear_real _ _ _ (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (clear_den hk hz (w:=x) (by simp))))
  · exact norm_one

lemma clearAll_real (t : ℕ) (x : ℝ) : ‖clearAll C t z x‖ = 1 := by
  rw [clearAll,norm_prod]
  refine prod_eq_one fun i _ => ?_
  rw [norm_prod]
  exact prod_eq_one fun n _ => clearAt_real hp hz x i n

lemma clearAll_lower {t k : ℕ} (hk : Fintype.card I ≤ k) (hw : w.im ≤ 0) (hw' : -(1/4) ≤ w.im) :
    (1/5:ℝ)^(t*k) ≤ ‖clearAll C t z w‖ := by
  have h (i : I) (n : ℕ) : 1/5 ≤ ‖clearAt C z w i n‖ := by
    unfold clearAt
    split_ifs with h
    · obtain ⟨j,hj⟩ := h
      obtain ⟨k,hk,he⟩ := hp j i n hj
      rw [he]
      exact (clear_phase hk hz hw hw').2
    · rw [norm_one]; norm_num
  rw [clearAll,norm_prod]
  calc
    _ ≤ (1/5:ℝ)^(t*Fintype.card I) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left _ hk)
    _ = ∏ _i : I, (1/5:ℝ)^t := by rw [prod_const,card_univ,← pow_mul]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
      rw [norm_prod]
      calc
        _ = ∏ _n ∈ range t, (1/5:ℝ) := by rw [prod_const,card_range]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun n _ => h i n

lemma weight_clear {t : ℕ} (hc : ∀ j i, C.pos j i ≤ t) (hw : w.im ≤ 0) (hw' : -(1/4) ≤ w.im)
    (j : J) : rawComplex C (z+w) j * clearAll C t z w = weightAll C t z w j := by
  have hr : rawComplex C (z+w) j = ∏ i, ∏ n ∈ range t,
      if n < C.pos j i then rationalPhase (C.diff i n) (z+w) else 1 := by
    rw [rawComplex]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_filter]
    refine prod_congr ?_ fun _ _ => rfl
    ext n
    simp only [mem_range,mem_filter]
    exact ⟨fun h => ⟨h.trans_le (hc j i),h⟩,And.right⟩
  rw [hr,clearAll,weightAll,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun n _ => ?_
  split_ifs with h
  · obtain ⟨k,hk,he⟩ := hp j i n h
    rw [clearAt,ite_eq_left ⟨j,h⟩,he]
    exact (clear_phase hk hz hw hw').1
  · rw [one_mul]

lemma weight_differentiable (t : ℕ) (hw : w.im ≤ 0) (j : J) :
    DifferentiableAt ℂ (fun w => weightAll C t z w j) w := by
  unfold weightAll
  refine DifferentiableAt.fun_finsetProd fun i _ => DifferentiableAt.fun_finsetProd fun n _ => ?_
  by_cases h : n < C.pos j i
  · obtain ⟨k,hk,he⟩ := hp j i n h
    simp only [ite_eq_left h,he]
    exact (clear_differentiable hk hz hw).2
  · simp only [ite_eq_right h]
    unfold clearAt
    by_cases h' : ∃ j, n < C.pos j i
    · obtain ⟨j',hj⟩ := h'
      obtain ⟨k,hk,he⟩ := hp j' i n hj
      simp only [ite_eq_left (⟨j',hj⟩ : ∃ j, n < C.pos j i),he]
      exact (clear_differentiable hk hz hw).1
    · simp only [ite_eq_right h']
      exact differentiableAt_const _

lemma weight_bounded [Fintype J] (t : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, w.im ≤ 0 → ∀ j,
    ‖weightAll C t z w j‖ ≤ M := by
  have h (j : J) (i : I) (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, w.im ≤ 0 →
      ‖if n < C.pos j i then cleared (C.diff i n) z w else clearAt C z w i n‖ ≤ M := by
    by_cases h : n < C.pos j i
    · obtain ⟨k,hk,he⟩ := hp j i n h
      obtain ⟨M,hM,hb⟩ := clear_bounded hk hz
      refine ⟨M,by linarith,fun w hw => ?_⟩
      rw [ite_eq_left h,he]
      exact (hb w hw).2
    · by_cases h' : ∃ j, n < C.pos j i
      · obtain ⟨j',hj⟩ := h'
        obtain ⟨k,hk,he⟩ := hp j' i n hj
        obtain ⟨M,hM,hb⟩ := clear_bounded hk hz
        refine ⟨M,by linarith,fun w hw => ?_⟩
        rw [ite_eq_right h,clearAt,ite_eq_left ⟨j',hj⟩,he]
        exact (hb w hw).1
      · refine ⟨1,zero_le_one,fun w _ => ?_⟩
        rw [ite_eq_right h,clearAt,ite_eq_right h',norm_one]
  choose M hM hb using h
  refine ⟨∑ j, ∏ i, ∏ n ∈ range t, M j i n,sum_nonneg fun j _ => prod_nonneg fun i _ =>
    prod_nonneg fun n _ => hM j i n,fun w hw j => ?_⟩
  refine le_trans ?_ (single_le_sum (f:=fun j => ∏ i, ∏ n ∈ range t, M j i n)
    (fun j _ => prod_nonneg fun i _ => prod_nonneg fun n _ => hM j i n) (mem_univ j))
  rw [weightAll,norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun n _ => hb j i n w hw

end Weights

section
variable {d N : ℕ} [NeZero d] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : LaxFamily.Rep G ι}
  {J I : Type} [Fintype J] [Fintype I]
  {P : PairSpectrum A V J} {C : Coordinates J I} {t k : ℕ} {z w : ℂ}

omit [Nonempty ι] [NeZero d] in
lemma upper_gate (hp : Phases C) (hw : -1 < w.im) :
    DifferentiableAt ℂ (spectralGate P C) w := by
  unfold spectralGate PairSpectrum.op rawComplex
  refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.smul_const ?_ _
  refine DifferentiableAt.fun_finsetProd fun i _ => DifferentiableAt.fun_finsetProd fun n hn => ?_
  obtain ⟨k,hk,he⟩ := hp j i n (mem_range.mp hn)
  rw [he]
  exact phase_differentiable hk hw

/-- Two gates at conjugate rapidities, displaced by `w`, in the basis `L`. -/
def pairAt (U : ℂ → PairM ι (Fin d)) (L D : Mat (ι × ι)) (z w : ℂ) : PairM (ι × ι) (Fin d) :=
  auxHom _ (Fin d) L * ordered U U (z+w) (conj z+w) * auxHom _ (Fin d) D

omit [Nonempty ι] [NeZero d] in
lemma sandwich_differentiable {X Y : ℂ → PairM ι (Fin d)} (L D : Mat (ι × ι))
    (hx : DifferentiableAt ℂ X w) (hy : DifferentiableAt ℂ Y w) :
    DifferentiableAt ℂ (fun w => auxHom (ι × ι) (Fin d) L * (gA ι (X w) * gB ι (Y w)) *
      auxHom (ι × ι) (Fin d) D) w := by
  have h₁ : DifferentiableAt ℂ (fun w => gA ι (X w)) w :=
    ((gA ι).toLinearMap.toContinuousLinearMap.differentiableAt (x:=X w)).comp w hx
  have h₂ : DifferentiableAt ℂ (fun w => gB ι (Y w)) w :=
    ((gB ι).toLinearMap.toContinuousLinearMap.differentiableAt (x:=Y w)).comp w hy
  exact ((differentiableAt_const _).fun_mul (h₁.fun_mul h₂)).fun_mul (differentiableAt_const _)

omit [Nonempty ι] [NeZero d] in
lemma sandwich_norm (L D : Mat (ι × ι)) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (X Y : PairM ι (Fin d)) (M : ℝ),
    ‖X‖ ≤ M → ‖Y‖ ≤ M → ‖auxHom (ι × ι) (Fin d) L * (gA ι X * gB ι Y) * auxHom (ι × ι) (Fin d) D‖ ≤
      c * M^2 := by
  let f := (gA (d:=d) (α:=ι) ι).toLinearMap.toContinuousLinearMap
  let g := (gB (d:=d) (β:=ι) ι).toLinearMap.toContinuousLinearMap
  refine ⟨‖auxHom (ι × ι) (Fin d) L‖ * (‖f‖ * ‖g‖) * ‖auxHom (ι × ι) (Fin d) D‖,by positivity,
    fun X Y M hX hY => ?_⟩
  have h₁ : ‖gA ι X‖ ≤ ‖f‖ * M := (f.le_opNorm X).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
  have h₂ : ‖gB ι Y‖ ≤ ‖g‖ * M := (g.le_opNorm Y).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
  have h₃ : ‖gA ι X * gB ι Y‖ ≤ (‖f‖ * M) * (‖g‖ * M) := (norm_mul_le _ _).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))
  refine (norm_mul_le _ _).trans ?_
  calc
    _ ≤ (‖auxHom (ι × ι) (Fin d) L‖ * ((‖f‖ * M) * (‖g‖ * M))) * ‖auxHom (ι × ι) (Fin d) D‖ := by
      refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)
    _ = _ := by ring

variable (hp : Phases C) (hc : ∀ j i, C.pos j i ≤ t) (hk : Fintype.card I ≤ k)
  (hz : z ∈ strip) {L D : Mat (ι × ι)}

omit [Nonempty ι] [NeZero d] in
include hp in
lemma pair_differentiable (hw' : |z.im| < w.im + 1) :
    DifferentiableAt ℂ (pairAt (spectralGate P C) L D z) w := by
  have hz' := abs_lt.mp hw'
  have h (y : ℂ) (hy : -1 < (y+w).im) :
      DifferentiableAt ℂ (fun w => spectralGate P C (y+w)) w :=
    DifferentiableAt.comp (g:=spectralGate P C) (f:=fun w => y+w) w (upper_gate hp hy) (by fun_prop)
  exact sandwich_differentiable L D (h z (by rw [Complex.add_im]; linarith))
    (h (conj z) (by rw [Complex.add_im,Complex.conj_im]; linarith))

variable (hu : ∀ x : ℝ, (pairAt (spectralGate P C) L D z x)ᴴ * pairAt (spectralGate P C) L D z x = 1)
include hp hc hk hz hu

/-- A pair of rows is bounded near the real axis, uniformly in the rapidity and the basis. -/
theorem pair_bounded (hw : |w.im| ≤ 1/4) :
    ‖pairAt (spectralGate P C) L D z w‖ ≤ 5^(2*(t*k)) := by
  have hz' := abs_lt.mp (show |z.im| < 1/2 from hz)
  have hzc := conj_strip hz
  have hr (x : ℝ) : ‖pairAt (spectralGate P C) L D z x‖ ≤ 1 := by
    have h : ‖pairAt (spectralGate P C) L D z x‖ * ‖pairAt (spectralGate P C) L D z x‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self,hu]
      exact (unitary_norm (A:=(1 : PairM (ι × ι) (Fin d))) (by simp)).le
    nlinarith [norm_nonneg (pairAt (spectralGate P C) L D z x)]
  obtain ⟨c,hc₀,hs⟩ := sandwich_norm (d:=d) L D
  have h5 : (1:ℝ) ≤ 5^(2*(t*k)) := one_le_pow₀ (by norm_num)
  rcases le_total 0 w.im with h₀|h₀
  · refine le_trans (upper_max (M:=c*(5^(t*k))^2) (fun y hy => ?_) (fun y hy => ?_) hr h₀) h5
    · exact pair_differentiable hp ((show |z.im| < 1/2 from hz).trans (by linarith))
    · refine hs _ _ _ ?_ ?_
      · exact spectral_norm P (by positivity) (raw_norm hp hc hk (by rw [Complex.add_im]; linarith))
      · exact spectral_norm P (by positivity) (raw_norm hp hc hk
          (by rw [Complex.add_im,Complex.conj_im]; linarith))
  · have hw' : -(1/4) ≤ w.im := (abs_le.mp hw).1
    let F (z y : ℂ) := P.op (weightAll C t z y)
    let H (y : ℂ) := auxHom (ι × ι) (Fin d) L * (gA ι (F z y) * gB ι (F (conj z) y)) *
      auxHom (ι × ι) (Fin d) D
    have hF {z y : ℂ} (hz : z ∈ Kpz.Profile.Cut.strip) (hy : y.im ≤ 0) (hy' : -(1/4) ≤ y.im) :
        F z y = clearAll C t z y • spectralGate P C (z+y) := by
      have he : weightAll C t z y = fun j => clearAll C t z y * rawComplex C (z+y) j :=
        funext fun j => by rw [← weight_clear hp hz hc hy hy' j,mul_comm]
      change P.op _ = _ • P.op _
      rw [he]
      simp only [PairSpectrum.op,smul_sum,smul_smul]
    have hH {y : ℂ} (hy : y.im ≤ 0) (hy' : -(1/4) ≤ y.im) :
        ‖H y‖ = ‖clearAll C t z y‖ * ‖clearAll C t (conj z) y‖ * ‖pairAt (spectralGate P C) L D z y‖ := by
      have he : H y = (clearAll C t z y * clearAll C t (conj z) y) • pairAt (spectralGate P C) L D z y := by
        unfold H pairAt ThermalDefect.ordered
        rw [hF hz hy hy',hF hzc hy hy',map_smul,map_smul,smul_mul_smul_comm,Matrix.mul_smul,
          Matrix.smul_mul]
      rw [he,norm_smul,norm_mul]
    obtain ⟨M,hM,hb⟩ := weight_bounded hp hz t
    obtain ⟨M',hM',hb'⟩ := weight_bounded hp hzc t
    have hl : ‖H w‖ ≤ 1 := by
      refine lower_max (G:=H) (M:=c*(M+M')^2) (fun y hy => ?_) (fun y hy => ?_) (fun x => ?_) h₀
      · refine sandwich_differentiable L D ?_ ?_
        · exact DifferentiableAt.fun_sum fun j _ => (weight_differentiable hp hz t hy j).smul_const _
        · exact DifferentiableAt.fun_sum fun j _ => (weight_differentiable hp hzc t hy j).smul_const _
      · refine hs _ _ _ ?_ ?_
        · exact spectral_norm P (by positivity) fun j => (hb y hy j).trans (by linarith)
        · exact spectral_norm P (by positivity) fun j => (hb' y hy j).trans (by linarith)
      · rw [hH (by simp) (by simp),clearAll_real hp hz,clearAll_real hp hzc,one_mul,one_mul]
        exact hr x
    rw [hH h₀ hw'] at hl
    have h₁ := clearAll_lower hp hz hk h₀ hw' (t:=t)
    have h₂ := clearAll_lower hp hzc hk h₀ hw' (t:=t)
    have h₃ : (1/5:ℝ)^(t*k) * (1/5)^(t*k) * ‖pairAt (spectralGate P C) L D z w‖ ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hl
      exact mul_le_mul h₁ h₂ (by positivity) (norm_nonneg _)
    rw [← pow_add,← two_mul,one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one] at h₃
    exact h₃

end

end Kpz.ThermalPressure.Kernel
