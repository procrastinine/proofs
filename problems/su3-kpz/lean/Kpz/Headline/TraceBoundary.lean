import Kpz.Setting.OpenChain

/-!
# Comparing the open and infinite evolutions

An observable evolved inside the finite box is still supported there.
Projecting away the two endpoints leaves an observable on which the
generators for all larger boxes agree. The finite-volume locality
estimate controls the error of this projection. We compare two finite
evolutions before taking the larger box to infinity, so every derivative
used in the comparison is a derivative of a finite-volume orbit.
-/

noncomputable section

open Filter Real Set Matrix
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.Setting.Bond

open Kpz.Rows

variable {d : ℕ} [NeZero d] (B : Bond d) {n m : ℕ}

private abbrev box (n : ℕ) := Iv (-(n : ℤ)) (2*n+1)
private abbrev generator (n : ℕ) := B.KΛ (-(n : ℤ)) (2*n+1)
private abbrev orbit (n : ℕ) := B.UΛ (-(n : ℤ)) (2*n+1)

private lemma inside_box {v : Hs d} (hv : v ∈ HL (Iv 0 1)) (n : ℕ) :
    v ∈ HL (box n) :=
  HL_mono (Iv_subset (by omega) (by omega)) hv

private lemma orbit_mem {v : Hs d} (hv : v ∈ HL (Iv 0 1)) (n : ℕ) (s : ℝ) :
    B.orbit n s v ∈ HL (box n) := by
  rw [← emb_eq_of_mem (inside_box hv n), orbit, ← B.emb_evo]
  exact emb_mem _ _

private lemma generator_norm {v : Hs d} (hv : v ∈ HL (box n)) (m : ℕ) :
    ‖B.generator m v‖ ≤ 4 * (n+1 : ℝ) * B.M * ‖v‖ := by
  have h := B.norm_KΛ_pow_le (-(m : ℤ)) (2*m+1) 1 _ _ v hv
  have he : (((2*n+1+1).factorial : ℝ) / (2*n+1).factorial) = 2*(n+1 : ℝ) := by
    have h₀ : ((2*n+1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [pow_one, pow_one, he] at h
  exact h.trans (by ring_nf; exact le_rfl)

private lemma boundary_difference (hn : 1 ≤ n) (hnm : n ≤ m) {v : Hs d}
    (hv : v ∈ HL (box n)) :
    ‖B.generator n v - B.generator m v‖ ≤ 8 * (n+1 : ℝ) * B.M *
      (‖v - EL (Ns (-n)) v‖ + ‖v - EL (Ns n) v‖) := by
  let w := EL (Ns (-n) ∩ Ns n) v
  have hw : w ∈ HL (box (n-1)) := by
    have hi : (Ns (-(n:ℤ)) ∩ Ns n) ∩ box n ⊆ box (n-1) := by
      intro x hx
      simp only [Ns, box, Iv, mem_inter_iff, mem_ofPred_eq] at hx ⊢
      omega
    have h := HL_mono hi (EL_mem _ v)
    rw [← EL_EL_inter, EL_of_mem hv] at h
    exact h
  have he : B.generator n w = B.generator m w := by
    unfold generator
    rw [B.KΛ_frame hw (b := -(n:ℤ)) (L := 2*n+1) (by omega) (by omega),
      B.KΛ_frame hw (b := -(m:ℤ)) (L := 2*m+1) (by omega) (by omega)]
  have hw' : w ∈ HL (box n) := HL_mono (Iv_subset (by omega) (by omega)) hw
  have hν := Submodule.sub_mem _ hv hw'
  have hδ : ‖v-w‖ ≤ ‖v - EL (Ns (-n)) v‖ + ‖v - EL (Ns n) v‖ :=
    norm_sub_EL_inter _ _ _
  have hM := B.M_pos
  calc
    _ = ‖B.generator n (v-w) - B.generator m (v-w)‖ := by rw [map_sub, map_sub, he]; congr 1; abel
    _ ≤ ‖B.generator n (v-w)‖ + ‖B.generator m (v-w)‖ := norm_sub_le _ _
    _ ≤ 4 * (n+1 : ℝ) * B.M * ‖v-w‖ + 4 * (n+1 : ℝ) * B.M * ‖v-w‖ :=
      add_le_add (B.generator_norm hν n) (B.generator_norm hν m)
    _ = 8 * (n+1 : ℝ) * B.M * ‖v-w‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ (by positivity)

private lemma endpoint_tail {v : Hs d} (hv : v ∈ HL (Iv 0 1)) (n : ℕ) (y : ℤ)
    (hy : y = -(n:ℤ) ∨ y = n) {s t : ℝ} (hs : s ∈ Icc 0 t) :
    ‖B.orbit n s v - EL (Ns y) (B.orbit n s v)‖ ≤ ‖v‖ * exp (32*B.M*t - n) := by
  have hM := B.M_pos
  have h := B.tailΛ (-(n:ℤ)) (2*n+1) hv n y (by omega) s
  rw [abs_of_nonneg hs.1] at h
  refine h.trans ?_
  rw [mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
  have hs₀ := hs.1
  refine (decay_le (x := 8*B.M*s) (by positivity) n).trans (exp_le_exp.mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left hs.2 hM.le]

private lemma orbit_deriv {v : Hs d} (hv : v ∈ Loc d) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun u => B.orbit n u v) (Complex.I • B.generator n (B.orbit n s v)) s := by
  simpa [orbit, generator] using B.hasDerivAt_UΛ (-(n:ℤ)) (2*n+1) hv 1 s

private lemma comparison_deriv {v w : Hs d} (hv : v ∈ Loc d) (hw : w ∈ Loc d)
    (n m : ℕ) (s t : ℝ) :
    HasDerivAt (fun u => ⟪B.orbit m (u-t) w, B.orbit n u v⟫_ℂ)
      (Complex.I * ⟪B.orbit m (s-t) w, B.generator n (B.orbit n s v) -
        B.generator m (B.orbit n s v)⟫_ℂ) s := by
  have hleft : HasDerivAt (fun u => B.orbit m (u-t) w)
      (Complex.I • B.generator m (B.orbit m (s-t) w)) s := by
    simpa [Function.comp_def] using (B.orbit_deriv hw m (s-t)).scomp s
      ((hasDerivAt_id' s).sub_const t)
  refine (hleft.inner ℂ (B.orbit_deriv hv n s)).congr_deriv ?_
  rw [inner_smul_right, inner_smul_left, Complex.conj_I, inner_sub_right,
    show ⟪B.generator m (B.orbit m (s-t) w), B.orbit n s v⟫_ℂ =
      ⟪B.orbit m (s-t) w, B.generator m (B.orbit n s v)⟫_ℂ from B.KΛ_symm _ _ _ _]
  ring

private lemma finite_comparison {v w : Hs d} (hv : v ∈ HL (Iv 0 1)) (hw : w ∈ Loc d)
    (hn : 1 ≤ n) (hnm : n ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ‖⟪w, B.orbit n t v⟫_ℂ - ⟪B.orbit m (-t) w, v⟫_ℂ‖ ≤
      ‖w‖ * (16 * (n+1 : ℝ) * B.M * (‖v‖ * exp (32*B.M*t - n))) * t := by
  have hder (s : ℝ) (_ : s ∈ Icc 0 t) :=
    (B.comparison_deriv (mem_Loc_of_mem hv) hw n m s t).hasDerivWithinAt (s := Icc 0 t)
  have hbound (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖Complex.I * ⟪B.orbit m (s-t) w, B.generator n (B.orbit n s v) -
        B.generator m (B.orbit n s v)⟫_ℂ‖ ≤
        ‖w‖ * (16 * (n+1 : ℝ) * B.M * (‖v‖ * exp (32*B.M*t - n))) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [show ‖B.orbit m (s-t) w‖ = ‖w‖ from B.norm_UΛ _ _ _ _]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (B.boundary_difference hn hnm (B.orbit_mem hv n s)).trans ?_
    have hst : s ∈ Icc 0 t := ⟨hs.1, hs.2.le⟩
    have hM := B.M_pos
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (B.endpoint_tail hv n _ (Or.inl rfl) hst) (B.endpoint_tail hv n _ (Or.inr rfl) hst))
      (by positivity)).trans ?_
    ring_nf
    exact le_rfl
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ⟨ht, le_rfl⟩
  simpa only [orbit, sub_self, B.UΛ_zero, zero_sub, sub_zero] using h

/-- Open-chain approximation at a fixed time, uniform in the test observable.
The initial observable is supported at the origin. -/
theorem open_pair_error {v w : Hs d} (hv : v ∈ HL (Iv 0 1)) (hw : w ∈ Loc d)
    (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ‖⟪w, B.UΛ (-(n:ℤ)) (2*n+1) t v⟫_ℂ - ⟪w, B.U t v⟫_ℂ‖ ≤
      ‖w‖ * (16 * (n+1 : ℝ) * B.M * (‖v‖ * exp (32*B.M*t - n))) * t := by
  have h := ((B.tendsto_UΛ (-t) w).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v)))
  rw [B.inner_U_left, neg_neg] at h
  refine le_of_tendsto ((tendsto_const_nhds.sub h).norm) ?_
  filter_upwards [eventually_ge_atTop n] with m hm using B.finite_comparison hv hw hn hm ht

end Kpz.Setting.Bond
