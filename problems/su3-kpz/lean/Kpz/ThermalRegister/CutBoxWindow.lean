import Kpz.ThermalRegister.CutTraceBound

/-!
# Comparing two embedded thermal pairs in a free chain

If both boxes have margins proportional to the radius of the common
central interval, the variation of the two expectations is smaller than
any fixed geometric rate in that radius. Only the proportionality
factor depends on the requested rate.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] (η : Bond d) (β : ℝ) {m : ℕ}

omit [Fintype α] [DecidableEq α] in
lemma boxPad_nested (hlm : l ≤ m) (hmn : m ≤ n) (X : Joint α d (edges l+1)) :
    boxPad m n (boxPad l m X) = boxPad l n X := by
  rw [boxPad,boxPad,boxPad,pad_nested_joint (boxFits hmn) (boxFits hlm),
    show n-m+(m-l)=n-l by omega]

lemma boxPad_gibbs (h : l ≤ n) (X : Joint α d (edges l+1)) :
    gibbs (free η α (edges n)) β (boxPad l n X) =
      openWindow η β (ptrA X) (n-l) (n-l) := by
  rw [free,gibbs_joint,boxPad,ptrA_pad]
  exact (window_eq η β _ (by unfold edges; omega)).symm

lemma free_windows {q : ℝ} (hq : 0 < q) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {l m n : ℕ},
        1 ≤ l → K*l ≤ m → m ≤ n → ∀ X Y : Joint α d (edges l+1),
        ‖gibbs (free η α (edges n)) β (boxPad l n (Xᴴ * Y)) -
          gibbs (free η α (edges m)) β (boxPad l m (Xᴴ * Y))‖ ≤
          C * (1/q)^l * thermal η β X * thermal η β Y := by
  obtain ⟨P⟩ := buffer_exists (one_le_correctionBound η β)
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (q * traceGrowth β η) P.rate
  refine ⟨3*J+3,by omega,2 * P.change,mul_pos (by norm_num) P.change_pos,?_⟩
  intro α _ _ _ l m n hl hm hn X Y
  have hp := one_pos.trans P.rate
  have hC := P.change_pos
  have hx := thermal_nonneg η β X
  have hy := thermal_nonneg η β Y
  have hmargin : 3*(J*l)+2 ≤ m-l := by rw [add_mul,mul_assoc] at hm; omega
  rw [boxPad_gibbs η β (by omega),boxPad_gibbs η β (by omega),norm_sub_rev]
  apply le_of_mul_le_mul_right _ (pow_pos hp (J*l))
  refine (window_compare η β _ P le_rfl hmargin (by omega)
    (show m-l ≤ n-l by omega) (by omega)).trans ?_
  refine (mul_le_mul_of_nonneg_left (trace_window β η hl X Y) (by positivity)).trans ?_
  have hc := traceGrowth_pos β η
  have hj := pow_le_pow_left₀ (mul_nonneg hq.le hc.le) hJ.le l
  rw [← pow_mul] at hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (by positivity))
  rw [mul_pow,one_div,inv_pow]
  field_simp
  exact le_of_eq (by ring)

end Auxiliary
end Kpz.ThermalTransport
