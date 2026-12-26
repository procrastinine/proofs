import Kpz.Graded.FreshNorm
import Kpz.Graded.Row
import Kpz.Rows.GateFresh
import Kpz.CurrentBound.Compressed

/-!
# Fresh registers in the two orientations of the graded row

With rapidity equal to the number of particles, the squared norm of
the channel from a traceless site input to a fresh register is O(1/s).
-/

noncomputable section

open Matrix Finset Kpz.Rows Kpz.CurrentBound Kpz.LaxFamily
open scoped ComplexConjugate Kronecker

namespace Kpz.Graded

variable {d : ℕ} (odd : Fin d → Prop) [DecidablePred odd] (s : ℕ)

lemma norm_linearPart {x : ℂ} {f : Fin d → Fin d → ℂ} (hx : ‖x‖ ≤ 2 * s)
    (hf : ∀ a b, ‖f a b‖ = 1) (b c : Fin d) : ‖linearPart x f b c‖ ≤ 4 * s := by
  unfold linearPart
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_star, norm_star, hf, hf]
  linarith

lemma linear_cancel : star (offset s s) * Complex.I + star Complex.I * offset s s = 1 - s := by
  simp only [offset, star_sub, star_mul', star_div₀, star_natCast, star_one, star_ofNat,
    show star Complex.I = -Complex.I from Complex.conj_I, Complex.star_def, Complex.conj_ofReal]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

lemma norm_entry_le_hn {α : Type} [Fintype α] [DecidableEq α] (Y : Matrix α α ℂ) (a b : α) :
    ‖Y a b‖ ≤ hn Y := by
  apply le_of_sq_le_sq _ (hn_nonneg _)
  rw [hn_hs, hs]
  exact (single_le_sum (f := fun i => ‖Y a i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)).trans
    (single_le_sum (f := fun j => ∑ i, ‖Y j i‖ ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))

def freshFactor (d : ℕ) := (d : ℝ)^3 * (freshConst d)^2

lemma freshFactor_pos [NeZero d] : 0 < freshFactor d := by
  have : 0 < d := NeZero.pos _; unfold freshFactor freshConst; positivity

lemma ntr_hn {α : Type} [Fintype α] [DecidableEq α] (Y : Matrix α α ℂ) :
    (ntr (Yᴴ * Y)).re = (Fintype.card α : ℝ)⁻¹ * hn Y ^ 2 := by
  rw [hn_sq, ntr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

private lemma gram_fresh [NeZero d] [Nonempty (Sec odd s)] (hs : 1 ≤ s)
    {U : Matrix (Sec odd s × Fin d) (Sec odd s × Fin d) ℂ} {z : ℂ}
    (Z : Fin d → Fin d → Matrix (Sec odd s) (Sec odd s) ℂ)
    (h : ∀ b c, gram U b c = (((wt s s)⁻¹ : ℝ) : ℂ) • ((if b = c then z • 1 else 0) + Z b c))
    (hZ : ∀ b c, hn (Z b c) ≤
      freshConst d * Real.sqrt (Fintype.card (Sec odd s)) * s * Real.sqrt s) :
    FreshC U (freshFactor d / s) := by
  intro Y hY
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hC : (0 : ℝ) < Fintype.card (Sec odd s) := by positivity
  let B := freshConst d * Real.sqrt (Fintype.card (Sec odd s)) * s * Real.sqrt s
  have hB : 0 ≤ B := by unfold B freshConst; positivity
  have h1 : hn (∑ b, ∑ c, Y b c • Z b c) ≤ (d : ℝ) * (d * (hn Y * B)) := by
    refine (hn_sum_le _ _).trans ?_
    have hc (x : ℝ) : (d : ℝ) * x = ∑ _i : Fin d, x := by simp [nsmul_eq_mul]
    rw [hc]
    refine sum_le_sum fun b _ => (hn_sum_le _ _).trans ?_
    rw [hc]
    refine sum_le_sum fun c _ => ?_
    rw [hn_smul]
    exact mul_le_mul (norm_entry_le_hn Y b c) (hZ b c) (hn_nonneg _) (hn_nonneg _)
  rw [traceless_gram hY Z h, ntr_hn, ntr_hn, Fintype.card_fin, hn_smul, hn_smul,
    norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (wt_pos _ _).le)]
  have hY' := hn_nonneg Y
  calc _ ≤ (Fintype.card (Sec odd s) : ℝ)⁻¹ *
          ((d : ℝ)⁻¹ * (((s : ℝ)^2)⁻¹ * (d * (d * (hn Y * B)))))^2 := by
            have h2 := hn_nonneg (∑ b, ∑ c, Y b c • Z b c)
            have := wt_pos s s
            gcongr
            exact (wt_self hs).1
       _ = _ := by
         unfold B freshFactor
         simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
         field_simp

theorem gate_fresh [NeZero d] [Nonempty (Sec odd s)] (hs : 1 ≤ s) :
    FreshC (gate odd s s).R (freshFactor d / s) ∧
    FreshC (gate odd s s).Rᴴ (freshFactor d / s) := by
  constructor
  · refine gram_fresh odd s hs _ (in_gram odd s s) fun b c =>
      hn_residual_le odd s hs b c (norm_linearPart s (norm_offset s hs) ?_ b c) (norm_one) ?_
    · intro a b; rw [incoming, norm_mul, Complex.norm_I, norm_sg, one_mul]
    · intro hb hc
      rw [linearPart, incoming, incoming, sg_even hb, sg_even hc, mul_one, linear_cancel]
      ring
  · refine gram_fresh odd s hs _ (out_gram odd s s) fun b c => ?_
    have hu (a : Fin d) : (reg odd s).par a * ((reg odd s).par a)ᴴ = 1 := by
      rw [reg_par_star, (reg odd s).par_sq]
    rw [hn_mul_unitary_right (hu c), ← reg_par_star odd s b, hn_mul_unitary_left (hu b)]
    refine hn_residual_le odd s hs b c (norm_linearPart s ?_ ?_ b c) ?_ ?_
    · rw [norm_star]; exact norm_offset s hs
    · intro a b; rw [outgoing, norm_mul, norm_neg, Complex.norm_I, norm_sg, one_mul]
    · rw [norm_mul, norm_sg, norm_sg, one_mul]
    · intro hb hc
      rw [linearPart, outgoing, outgoing, sg_even hb, sg_even hc, mul_one, mul_one,
        star_star, ← show star Complex.I = -Complex.I from Complex.conj_I, star_star]
      linear_combination linear_cancel s

end Kpz.Graded
