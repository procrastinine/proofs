module

public import Quench.Protocol.Envelope

/-!
# From a pointwise gap bound to entire expansions

Counting each gap in at most two neighbouring singularities gives
a common integrable majorant for all systems and labels. The
pairing of gaps is allowed to vary with the configuration. The
cyclic gap at the cut can be shortened to the first time.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

variable {ι α : Type*} {W : ι → Marks α} {b C a : ℝ} {n : ℕ} {x : Angles n}

structure AngleBound (W : ι → Marks α) (C b : ℝ) : Prop where
  constant : 0 ≤ C
  exponent : 0 ≤ b
  threshold : b < 1/2
  support : ∀ i n l x, ¬Ordered x → W i n l x = 0
  meas : ∀ i n l, Measurable (W i n l)
  estimate : ∀ i n l x, Ordered x → ∃ τ, ‖W i n l x‖ ≤ C ^ n * gapProduct b τ x

theorem paired_gap_shortening (ho : Ordered x) (hb : 0 ≤ b) {g : Fin n → ℝ}
    (hg : ∀ j, gaps n x j ≤ g j) (τ : Equiv.Perm (Fin n)) :
    (∏ j, (min (g j) (g (τ j))) ^ (-b)) ≤ gapProduct b τ x := by
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · exact Real.rpow_nonneg (le_min ((ho.gaps_pos _).le.trans (hg j))
      ((ho.gaps_pos _).le.trans (hg (τ j)))) _
  exact Real.rpow_le_rpow_of_nonpos (lt_min (ho.gaps_pos _) (ho.gaps_pos _))
    (min_le_min (hg _) (hg _)) (neg_nonpos.mpr hb)

theorem AngleBound.envelope_bound (h : AngleBound W C b) (ha : 0 < a)
    (i : ι) (n : ℕ) (l : Fin n → α) (x : Angles n) :
    ‖W i n l x‖ ≤ envelope a C b n x := by
  by_cases ho : Ordered x
  · obtain ⟨τ,hτ⟩ := h.estimate i n l x ho
    exact hτ.trans (ho.gap_domination ha h.constant b τ)
  rw [h.support i n l x ho,norm_zero]
  exact envelope_nonneg ha.le h.constant b n x

theorem AngleBound.dominated (h : AngleBound W C b) :
    Dominated W (orderEnvelope C b) where
  support := h.support
  meas := h.meas
  bound i n l x := by
    by_cases hn : n = 0
    · subst n
      have ho : Ordered x := ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
      obtain ⟨τ,hτ⟩ := h.estimate i 0 l x ho
      simpa [gapProduct,orderEnvelope,envelope] using hτ
    exact h.envelope_bound (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) i n l x
  nonneg := orderEnvelope_nonneg h.constant b
  integrable := orderEnvelope_integrable h.threshold C
  tail _ hr := orderEnvelope_tail h.constant h.threshold hr

theorem AngleBound.integrated (h : AngleBound W C b) (i : ι) (n : ℕ) (l : Fin n → α) :
    (∫ x, ‖W i n l x‖) ≤
      (Real.exp 1 * C * normalizer b)^n * (n.factorial : ℝ) ^ (b-1) :=
  (integral_mono (h.dominated.int i n l).norm (h.dominated.integrable n)
    (h.dominated.bound i n l)).trans (orderEnvelope_factorial h.constant h.threshold n)

variable [Fintype α] {K : Marks α} {R : ℝ}

theorem AngleBound.tilt (h : AngleBound W C b) (ha : 0 < a)
    (hk : Controlled K R) (i : ι) (n : ℕ) :
    ‖orderTerm (W i) K n‖ ≤
      Real.exp a * (C * normalizer b * Fintype.card α * R * a ^ (b-1)) ^ n := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _l : Fin n → α, ∫ x, envelope a C b n x * R ^ n := by
      refine Finset.sum_le_sum fun l _ => norm_integral_le_of_norm_le
        ((envelope_integrable ha h.threshold C n).mul_const _) (.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul (h.envelope_bound ha i n l x) (hk.bound n l x) (norm_nonneg _)
        (envelope_nonneg ha.le h.constant b n x)
    _ = _ := by
      rw [integral_mul_const,envelope_integral ha h.threshold,Finset.sum_const,
        Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      ring

end Quench.Protocol
end
