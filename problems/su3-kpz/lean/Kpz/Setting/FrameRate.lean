import Kpz.Setting.OpenChain

/-!
# Finite and infinite volume dynamics, with a rate

For an operator `v` on the sites `[a, a + r)` and a frame `[b, b + L)` that contains the sites at
distance at most `n` from `[a, a + r)`, the dynamics of the open chain on the frame and the dynamics of
the infinite chain satisfy

  `‖τ^Λ_t(v) - τ_t(v)‖ ≤ 8 (L + 1) M ‖v‖ e^{32 M t - n} t`,  `t ≥ 0`,

in the Hilbert–Schmidt norm of `ℋ` (`norm_UΛ_sub_U_le`), where `M` is the norm bound of the bond. An
operator evolved inside a frame is still supported there. Projecting away the two end sites of the
frame leaves an operator on which the generators of all larger frames agree, and the tail estimate
`tailΛ` controls the error of this projection. The comparison is made between two finite frames before
the larger one tends to the infinite chain, so every derivative is that of a finite-volume orbit.
-/

noncomputable section

open Filter Real Set Matrix
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.Setting.Bond

open Kpz.Rows

variable {d : ℕ} [NeZero d] (B : Bond d) {a b b' : ℤ} {r L L' n : ℕ}

/-- The dynamics of a frame preserves the operators of the frame. -/
lemma UΛ_mem_frame {v : Hs d} (hv : v ∈ HL (Iv b L)) (s : ℝ) : B.UΛ b L s v ∈ HL (Iv b L) := by
  rw [← emb_eq_of_mem hv, ← B.emb_evo]
  exact emb_mem _ _

private lemma norm_KΛ_le_frame {v : Hs d} (hv : v ∈ HL (Iv b L)) :
    ‖B.KΛ b' L' v‖ ≤ 2 * (L + 1 : ℝ) * B.M * ‖v‖ := by
  have h := B.norm_KΛ_pow_le b' L' 1 _ _ v hv
  have he : (((L + 1).factorial : ℝ) / L.factorial) = L + 1 := by
    have h₀ : (L.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [pow_one, pow_one, he] at h
  exact h.trans (by ring_nf; exact le_rfl)

/-- On operators of the smaller frame, the generators of two nested frames differ by the parts that
meet the end sites of the smaller frame. -/
private lemma norm_KΛ_sub_KΛ_le (hL : 2 ≤ L) (hb : b' ≤ b) (hb' : b + L ≤ b' + L') {v : Hs d}
    (hv : v ∈ HL (Iv b L)) :
    ‖B.KΛ b L v - B.KΛ b' L' v‖ ≤ 4 * (L + 1 : ℝ) * B.M *
      (‖v - EL (Ns b) v‖ + ‖v - EL (Ns (b + L - 1)) v‖) := by
  let w := EL (Ns b ∩ Ns (b + L - 1)) v
  have hw : w ∈ HL (Iv (b + 1) (L - 2)) := by
    have hi : (Ns b ∩ Ns (b + L - 1)) ∩ Iv b L ⊆ Iv (b + 1) (L - 2) := by
      intro x hx
      simp only [Ns, Iv, mem_inter_iff, mem_ofPred_eq] at hx ⊢
      omega
    have h := HL_mono hi (EL_mem _ v)
    rw [← EL_EL_inter, EL_of_mem hv] at h
    exact h
  have he : B.KΛ b L w = B.KΛ b' L' w := by
    rw [B.KΛ_frame hw (b := b) (L := L) (by omega) (by omega),
      B.KΛ_frame hw (b := b') (L := L') (by omega) (by omega)]
  have hw' : w ∈ HL (Iv b L) := HL_mono (Iv_subset (by omega) (by omega)) hw
  have hν := Submodule.sub_mem _ hv hw'
  have hδ : ‖v - w‖ ≤ ‖v - EL (Ns b) v‖ + ‖v - EL (Ns (b + L - 1)) v‖ := norm_sub_EL_inter _ _ _
  have hM := B.M_pos
  calc
    _ = ‖B.KΛ b L (v - w) - B.KΛ b' L' (v - w)‖ := by rw [map_sub, map_sub, he]; congr 1; abel
    _ ≤ ‖B.KΛ b L (v - w)‖ + ‖B.KΛ b' L' (v - w)‖ := norm_sub_le _ _
    _ ≤ 2 * (L + 1 : ℝ) * B.M * ‖v - w‖ + 2 * (L + 1 : ℝ) * B.M * ‖v - w‖ :=
      add_le_add (B.norm_KΛ_le_frame hν) (B.norm_KΛ_le_frame hν)
    _ = 4 * (L + 1 : ℝ) * B.M * ‖v - w‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ (by positivity)

private lemma end_tail {v : Hs d} (hv : v ∈ HL (Iv a r)) (n : ℕ) (y : ℤ)
    (hy : y ≤ a - n ∨ a + r - 1 + n ≤ y) {s t : ℝ} (hs : s ∈ Icc 0 t) :
    ‖B.UΛ b L s v - EL (Ns y) (B.UΛ b L s v)‖ ≤ ‖v‖ * exp (32 * B.M * t - n) := by
  have hM := B.M_pos
  have h := B.tailΛ b L hv n y (Or.inr hy) s
  rw [abs_of_nonneg hs.1] at h
  refine h.trans ?_
  rw [mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
  have hs₀ := hs.1
  refine (decay_le (x := 8 * B.M * s) (by positivity) n).trans (exp_le_exp.mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left hs.2 hM.le]

private lemma orbit_deriv {v : Hs d} (hv : v ∈ Loc d) (b : ℤ) (L : ℕ) (s : ℝ) :
    HasDerivAt (fun u => B.UΛ b L u v) (Complex.I • B.KΛ b L (B.UΛ b L s v)) s := by
  simpa using B.hasDerivAt_UΛ b L hv 1 s

private lemma comparison_deriv {v w : Hs d} (hv : v ∈ Loc d) (hw : w ∈ Loc d) (s t : ℝ) :
    HasDerivAt (fun u => ⟪B.UΛ b' L' (u - t) w, B.UΛ b L u v⟫_ℂ)
      (Complex.I * ⟪B.UΛ b' L' (s - t) w, B.KΛ b L (B.UΛ b L s v) -
        B.KΛ b' L' (B.UΛ b L s v)⟫_ℂ) s := by
  have hleft : HasDerivAt (fun u => B.UΛ b' L' (u - t) w)
      (Complex.I • B.KΛ b' L' (B.UΛ b' L' (s - t) w)) s := by
    simpa [Function.comp_def] using (B.orbit_deriv hw b' L' (s - t)).scomp s
      ((hasDerivAt_id' s).sub_const t)
  refine (hleft.inner ℂ (B.orbit_deriv hv b L s)).congr_deriv ?_
  rw [inner_smul_right, inner_smul_left, Complex.conj_I, inner_sub_right,
    show ⟪B.KΛ b' L' (B.UΛ b' L' (s - t) w), B.UΛ b L s v⟫_ℂ =
      ⟪B.UΛ b' L' (s - t) w, B.KΛ b' L' (B.UΛ b L s v)⟫_ℂ from B.KΛ_symm _ _ _ _]
  ring

private lemma frame_comparison {v w : Hs d} (hv : v ∈ HL (Iv a r)) (hw : w ∈ Loc d)
    (hn : 1 ≤ n) (hb : b ≤ a - n) (hL : a + r + n ≤ b + L) (hb₂ : b' ≤ b) (hb' : b + L ≤ b' + L')
    {t : ℝ} (ht : 0 ≤ t) :
    ‖⟪w, B.UΛ b L t v⟫_ℂ - ⟪B.UΛ b' L' (-t) w, v⟫_ℂ‖ ≤
      ‖w‖ * (8 * (L + 1 : ℝ) * B.M * (‖v‖ * exp (32 * B.M * t - n))) * t := by
  have hvb : v ∈ HL (Iv b L) := HL_mono (Iv_subset (by omega) (by omega)) hv
  have hder (s : ℝ) (_ : s ∈ Icc 0 t) :=
    (B.comparison_deriv (b := b) (b' := b') (L := L) (L' := L') (mem_Loc_of_mem hv) hw s
      t).hasDerivWithinAt (s := Icc 0 t)
  have hbound (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖Complex.I * ⟪B.UΛ b' L' (s - t) w, B.KΛ b L (B.UΛ b L s v) -
        B.KΛ b' L' (B.UΛ b L s v)⟫_ℂ‖ ≤
        ‖w‖ * (8 * (L + 1 : ℝ) * B.M * (‖v‖ * exp (32 * B.M * t - n))) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [B.norm_UΛ]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (B.norm_KΛ_sub_KΛ_le (by omega) hb₂ hb' (B.UΛ_mem_frame hvb s)).trans ?_
    have hst : s ∈ Icc 0 t := ⟨hs.1, hs.2.le⟩
    have hM := B.M_pos
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (B.end_tail hv n _ (Or.inl hb) hst) (B.end_tail hv n _ (Or.inr (by omega)) hst))
      (by positivity)).trans ?_
    ring_nf
    exact le_rfl
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ⟨ht, le_rfl⟩
  simpa only [sub_self, B.UΛ_zero, zero_sub, sub_zero] using h

/-- **The open chain and the infinite chain, with a rate.** If the frame `[b, b + L)` contains the sites
at distance at most `n` from the support `[a, a + r)` of `v`, then the two evolutions of `v` differ by
at most `8 (L + 1) M ‖v‖ e^{32 M t - n} t` for `t ≥ 0`. -/
theorem norm_UΛ_sub_U_le {v : Hs d} (hv : v ∈ HL (Iv a r)) (hn : 1 ≤ n) (hb : b ≤ a - n)
    (hL : a + r + n ≤ b + L) {t : ℝ} (ht : 0 ≤ t) :
    ‖B.UΛ b L t v - B.U t v‖ ≤ 8 * (L + 1 : ℝ) * B.M * (‖v‖ * exp (32 * B.M * t - n)) * t := by
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * (L + 1 : ℝ) * B.M * (‖v‖ * exp (32 * B.M * t - n)) * t := ⟨_, rfl⟩
  have hM := B.M_pos
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨x, hx⟩ : ∃ x, x = B.UΛ b L t v - B.U t v := ⟨_, rfl⟩
  have hloc : ∀ w ∈ Loc d, ‖⟪w, x⟫_ℂ‖ ≤ ‖w‖ * C := by
    intro w hw
    have h := ((B.tendsto_UΛ (-t) w).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v)))
    rw [B.inner_U_left, neg_neg] at h
    rw [hx, inner_sub_right]
    refine le_of_tendsto ((tendsto_const_nhds.sub h).norm) ?_
    filter_upwards [eventually_ge_atTop (b.natAbs + L)] with m hm
    refine (B.frame_comparison hv hw hn hb hL (by omega) (by push_cast; omega) ht).trans (le_of_eq ?_)
    rw [hC]; ring
  have hall : ∀ w : Hs d, ‖⟪w, x⟫_ℂ‖ ≤ ‖w‖ * C := by
    have hcl : IsClosed {w : Hs d | ‖⟪w, x⟫_ℂ‖ ≤ ‖w‖ * C} :=
      isClosed_le (by fun_prop) (by fun_prop)
    intro w
    have hw : w ∈ closure ((Loc d : Submodule ℂ (Hs d)) : Set (Hs d)) := dense_Loc w
    exact hcl.closure_subset_iff.2 hloc hw
  rw [← hx, ← hC]
  have h := hall x
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ‖x‖ * ‖x‖ ≤ ‖x‖ * C := by
    simpa [pow_two] using h
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]; exact hC0
  · exact le_of_mul_le_mul_left h' h0

end Kpz.Setting.Bond
