import Kpz.ThermalCurrent.VertexQuadraticScaled

/-!
# Uniform bounds for the scaled letters

The norm bounds apply to either order of the generators. A first
commutator gains one inverse width and a nested commutator gains two.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder


variable [NeZero d] [Nonempty α]

theorem norm_letter (hv : 0 < V.cT) (hs : 1 ≤ s) (i : Bool) (a : Fin N) :
    ‖P.letter i a‖ ≤ ‖V.T‖ / V.cT * size h := by
  have he := (read_norm (V:=V) a _).trans (mul_le_mul_of_nonneg_left (P.norm_scaled hs i) (norm_nonneg _))
  rw [P.read_scaled,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hv,mul_comm]
  exact he

theorem norm_comm (hv : 0 < V.cT) (hs : 1 ≤ s)
    (i j : Bool) (a b : Fin N) :
    ‖adM (P.letter i a) (P.letter j b)‖ ≤ (‖V.T‖ / V.cT * rate V h) / s := by
  have he := (read_norm (V:=V) b _).trans
    (mul_le_mul_of_nonneg_left (P.first_scaled hs j i a) (norm_nonneg _))
  rw [read_ad,P.read_scaled,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hv] at he
  rw [div_mul_eq_mul_div,div_right_comm,le_div_iff₀ hv,mul_comm,mul_div_assoc]
  exact he

theorem norm_double (hv : 0 < V.cT) (hs : 1 ≤ s)
    (i j k : Bool) (a b c : Fin N) :
    ‖adM (P.letter i a) (adM (P.letter j b) (P.letter k c))‖ ≤
      (‖V.T‖ / V.cT * (rate V h)^2) / (s:ℝ)^2 := by
  have hd := P.ad_scaled hs k j b (P.letter i a)
    (div_nonneg (rate_nonneg V h) (Nat.cast_nonneg s)) (fun l => P.first_scaled hs l i a)
  have he := (read_norm (V:=V) c _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [read_ad,read_ad,P.read_scaled,map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hv] at he
  rw [div_mul_eq_mul_div,div_right_comm,le_div_iff₀ hv,mul_comm]
  refine he.trans_eq ?_
  ring

theorem control (hv : 0 < V.cT) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {s : ℕ} (P : Quadratic V α s h),
        1 ≤ s → ∀ (i j k : Bool) (a b c : Fin N),
        ‖P.letter i a‖ ≤ C ∧ ‖adM (P.letter i a) (P.letter j b)‖ ≤ C/s ∧
        ‖adM (P.letter i a) (adM (P.letter j b) (P.letter k c))‖ ≤ C/(s:ℝ)^2 := by
  let p := ‖V.T‖ / V.cT
  let C := 1+p*size h + p*rate V h + p*(rate V h)^2
  have hp : 0 ≤ p := by unfold p; positivity
  have h₁ := mul_nonneg hp (size_pos hh).le
  have h₂ := mul_nonneg hp (rate_nonneg V h)
  have h₃ := mul_nonneg hp (sq_nonneg (rate V h))
  refine ⟨C,by unfold C; linarith,?_⟩
  intro α _ _ _ s P hs i j k a b c
  have b₁ : p * size h ≤ C := by unfold C; linarith
  have b₂ : p * rate V h ≤ C := by unfold C; linarith
  have b₃ : p * (rate V h)^2 ≤ C := by unfold C; linarith
  exact ⟨(P.norm_letter hv hs i a).trans b₁,
    (P.norm_comm hv hs i j a b).trans (div_le_div_of_nonneg_right b₂ (Nat.cast_nonneg _)),
    (P.norm_double hv hs i j k a b c).trans (div_le_div_of_nonneg_right b₃ (sq_nonneg _))⟩

end Quadratic
end Kpz.ThermalCurrent
