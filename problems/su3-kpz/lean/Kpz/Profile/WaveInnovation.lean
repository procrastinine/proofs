import Kpz.Profile.WaveLagChannel

/-!
# Removing the predictable part of a cut charge

If the one-site auxiliary channel multiplies a charge by 1 − 1/W,
then W times the transported charge minus W − 1 times its left shift
is orthogonal to every observable strictly to the left of the cut.
Two charges can therefore be paired after this subtraction with no
Fourier denominator, even when their auxiliary spaces differ.
-/

noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]

variable {G : Gate α d} {Q : Matrix α α ℂ} {x : Hs d}


def innovation (W : ℂ) (b : Hs d) := W • b - (W-1) • Sh (-1) b

variable {a b : Hs d} {W V : ℂ}

lemma innovation_left (W : ℂ) (hb : b ∈ HL (Set.Iic 0)) :
    innovation W b ∈ HL (Set.Iic 0) :=
  Submodule.sub_mem _ (Submodule.smul_mem _ _ hb)
    (Submodule.smul_mem _ _ (shift_left_mem hb))

lemma charge_prediction {q : Matrix (Fin d) (Fin d) ℂ}
    (h : G.ChargeGate Q q (1 - 1/W)) (hw : W ≠ 0) (hx : x ∈ HL (Set.Iic 0)) :
    W * ⟪Sh (-1) x,G.bn Q 0⟫_ℂ = (W-1) * ⟪x,G.bn Q 0⟫_ℂ := by
  rw [inner_shift_bn G Q hx,G.Phi_Q h,bn_smul,inner_smul_right,← mul_assoc,
    mul_sub,mul_one,mul_div_cancel₀ _ hw]

lemma innovation_orthogonal (hx : x ∈ HL (Set.Iic 0))
    (h : ∀ y ∈ HL (Set.Iic 0), W * ⟪Sh (-1) y,b⟫_ℂ = (W-1)*⟪y,b⟫_ℂ) :
    ⟪Sh (-1) x,innovation W b⟫_ℂ = 0 := by
  rw [innovation,inner_sub_right,inner_smul_right,inner_smul_right,
    (Sh (-1)).inner_map_map,h x hx,sub_self]

lemma shift_power_left (hx : x ∈ HL (Set.Iic 0)) (m : ℕ) :
    Sh (-(m:ℤ)) x ∈ HL (Set.Iic 0) := by
  induction m with
  | zero => simpa only [Nat.cast_zero,neg_zero,Sh_zero] using hx
  | succ m ih =>
    rw [show -((m+1:ℕ):ℤ) = -1 + -(m:ℤ) by omega,← Sh_add]
    exact shift_left_mem ih

theorem innovation_shift (hx : x ∈ HL (Set.Iic 0))
    (h : ∀ y ∈ HL (Set.Iic 0), W * ⟪Sh (-1) y,b⟫_ℂ = (W-1)*⟪y,b⟫_ℂ)
    {m : ℕ} (hm : 0 < m) :
    ⟪innovation W b,Sh (-(m:ℤ)) x⟫_ℂ = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [show -((l+1:ℕ):ℤ) = -1 + -(l:ℤ) by omega,← Sh_add,← inner_conj_symm,
    innovation_orthogonal (shift_power_left hx l) h,map_zero]

theorem innovation_pair (ha : a ∈ HL (Set.Iic 0)) (hb : b ∈ HL (Set.Iic 0))
    (h : ∀ y ∈ HL (Set.Iic 0), W * ⟪Sh (-1) y,a⟫_ℂ = (W-1)*⟪y,a⟫_ℂ)
    (g : ∀ y ∈ HL (Set.Iic 0), V * ⟪Sh (-1) y,b⟫_ℂ = (V-1)*⟪y,b⟫_ℂ) :
    ⟪innovation W a,innovation V b⟫_ℂ = (conj W + V - 1) * ⟪a,b⟫_ℂ := by
  have he := congrArg (starRingEnd ℂ) (h b hb)
  rw [map_mul,map_mul,inner_conj_symm,inner_conj_symm,map_sub,map_one] at he
  rw [innovation,inner_sub_left,inner_smul_left,inner_smul_left,
    innovation_orthogonal ha g,mul_zero,sub_zero,innovation,inner_sub_right,
    inner_smul_right,inner_smul_right]
  linear_combination -(V-1) * he

end Kpz.Profile.Cut
