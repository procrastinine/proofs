import Kpz.ThermalRegister.CurrentAlphabet

/-!
# Local expansion of a unitary gate

At large rapidity the gate is the identity plus a skew-adjoint first
coefficient times a small parameter. We control the coefficients and
the remainder in the same class of register symbols. This gives
estimates for both orientations of every physical entry.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C : ℝ} {A : PairM α (Fin d)} {R : Gate α d}

structure Expansion (L : ι → Mat α) (ε t C : ℝ) (R : Gate α d) (A : PairM α (Fin d)) :
    Prop where
  herm : ∀ i, (L i)ᴴ = L i
  width : 0 ≤ ε
  small : 0 ≤ t
  size : t ≤ 1
  cost : 1 ≤ C
  skew : Aᴴ = -A
  main : Entries L ε A C
  rest : Entries L ε (R.R - 1 - (t:ℂ) • A) (C*t^2)

namespace Expansion

variable (h : Expansion L ε t C R A)
include h

lemma nonneg : 0 ≤ C := zero_le_one.trans h.cost

lemma leading : Entries L ε ((t:ℂ) • A) (C*t) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.small,mul_comm t]
    using h.main.smul (t:ℂ)

lemma shift : Entries L ε (R.R-1) (2*C*t) := by
  have he := h.leading.add h.rest
  rw [add_sub_cancel] at he
  have hx := mul_nonneg h.nonneg (mul_nonneg h.small (sub_nonneg.mpr h.size))
  exact he.mono h.width (by nlinarith)

lemma reverse (i j : Fin d) :
    Smooth L ε (entry i j (R.Rᴴ - 1)) (2*C*t) := by
  simpa only [← entry_star,conjTranspose_sub,conjTranspose_one] using
    Smooth.adjoint h.herm (h.shift j i).toSmooth

lemma reverse_error (i j : Fin d) :
    Smooth L ε (entry i j (R.Rᴴ - 1) + (t:ℂ) • entry i j A) (C*t^2) := by
  have e := Smooth.adjoint h.herm (h.rest j i).toSmooth
  rw [← entry_star,conjTranspose_sub,conjTranspose_sub,conjTranspose_one,
    conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,h.skew,smul_neg,
    sub_neg_eq_add,map_add,map_smul] at e
  exact e

lemma reverse_full [Nonempty α] (i j : Fin d) :
    Smooth L ε (entry i j R.Rᴴ) (3*C) := by
  have he := (h.reverse i j).add (Entries.one (d:=d) h.width i j).toSmooth
  rw [← map_add,sub_add_cancel] at he
  exact he.mono h.width (by nlinarith [h.cost,h.size])

lemma op_norm : ‖R.R-1‖ ≤ (d:ℝ)^2 * (2*C*t) := by
  conv_lhs => rw [entries (R.R - 1)]
  have hu (p : Fin d × Fin d) :
      ‖auxHom α (Fin d) (entry p.1 p.2 (R.R-1)) * siteHom α (Fin d) (eu p.1 p.2)‖ ≤ 2*C*t := by
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((norm_siteHom _ _).trans (norm_eu_le _ _))).trans
      ((norm_register _).trans (h.shift p.1 p.2).norm))
  refine (norm_sum_le_of_le _ fun p _ => hu p).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq]

end Expansion

end Kpz.ThermalRegister.Response

