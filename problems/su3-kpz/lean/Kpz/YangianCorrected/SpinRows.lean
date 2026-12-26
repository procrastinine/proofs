import Kpz.YangianCorrected.SpinLink
import Kpz.YangianCorrected.VectorScalar
import Kpz.YangianCorrected.PairControl
import Kpz.ThermalCurrent.ScaledRow

/-!
# The registers of a doublet as a family of rows

The gate of a spin register at a doublet site is linear in the
rapidity. The product of this gate with the number `x+i` is a quadratic
polynomial with leading coefficient one, and the additional factor has
no effect on conjugation. In this form the spin registers satisfy the
assumptions of the general averaging argument.
-/

noncomputable section
open Matrix hiding scalar
open Finset Complex Kpz.Yangian.Mixed Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting Kpz.Yangian
open Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Brackets
variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {α : Type} [Fintype α] [DecidableEq α] {T : Fin N → Mat α}

/-- The linear coefficient of a row commutes with the sum of the generators. -/
theorem leading_total (h : Brackets G T) (c : ℂ) (b : Fin N) :
    Commute (Mixed.leading V T c) (Mixed.pair (T b) (V.T b)) := by
  have hc (X : Mat α) (Y : Mat (Fin d)) : auxHom α (Fin d) X*siteHom _ _ Y = siteHom _ _ Y*auxHom α (Fin d) X :=
    aux_site_comm X Y
  have h₁ (a : Fin N) : T b*T a-T a*T b = I • ∑ e, (G.f b a e:ℂ) • T e := h b a
  have h₂ (a : Fin N) := V.comm b a
  have hs : ∑ a, (auxHom α (Fin d) (T b*T a-T a*T b)*siteHom _ _ (V.T a)+
      auxHom α (Fin d) (T a)*siteHom _ _ (V.T b*V.T a-V.T a*V.T b)) = 0 := by
    simp only [h₁,h₂,map_smul,map_sum,Finset.smul_sum,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      sum_add_distrib]
    rw [Finset.sum_comm,← sum_add_distrib]
    refine sum_eq_zero fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun e _ => ?_
    rw [G.f_anti23 b e a,ofReal_neg]
    module
  have hz : Commute (∑ a, auxHom α (Fin d) (T a)*siteHom _ _ (V.T a)) (Mixed.pair (T b) (V.T b)) := by
    refine (sub_eq_zero.mp ?_ : _ = _).symm
    rw [← hs,Mixed.pair,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [map_sub,map_mul,add_mul,mul_add,sub_mul,mul_sub]
    have e₁ : siteHom α (Fin d) (V.T b)*(auxHom α (Fin d) (T a)*siteHom _ _ (V.T a)) =
        auxHom α (Fin d) (T a)*(siteHom _ _ (V.T b)*siteHom _ _ (V.T a)) := by
      rw [← mul_assoc,← hc,mul_assoc]
    have e₂ : auxHom α (Fin d) (T a)*siteHom _ _ (V.T a)*auxHom α (Fin d) (T b) =
        auxHom α (Fin d) (T a)*auxHom α (Fin d) (T b)*siteHom _ _ (V.T a) := by
      rw [mul_assoc,← hc,mul_assoc]
    rw [e₁,e₂]
    simp only [mul_assoc]
    abel
  exact ((Commute.one_left _).smul_left _).add_left (hz.smul_left _)

end Kpz.ThermalCurrent.Brackets

namespace Kpz.Yangian.Corrected.HalfSpin
open Rotor Fundamental Symmetric SpinPair

/-- The gate times a number that depends only on the rapidity. -/
def polynomial (s : ℕ) (x : ℝ) : PairM (SymIdx 2 s) (Fin 2) := ((x:ℂ)+I) • flatten (gate s x)

/-- The absolute value of the polynomial. -/
def radius (s : ℕ) (x : ℝ) : ℝ := Real.sqrt (x^2+1)*length x s

lemma radius_pos (s : ℕ) (x : ℝ) : 0 < radius s x := mul_pos (Real.sqrt_pos.mpr (by positivity)) (length_pos x s)

lemma gate_left (s : ℕ) (x : ℝ) : (flatten (gate s x))ᴴ*flatten (gate s x) = ((length x s:ℂ)^2) • 1 := by
  rw [← flatten_adjoint,← map_mul,gate_adjoint,gate_cross,map_smul,map_one,← ofReal_pow (length x s),length_sq]
  push_cast
  rfl

lemma polynomial_left (s : ℕ) (x : ℝ) : (polynomial s x)ᴴ*polynomial s x = ((radius s x:ℂ)^2) • 1 := by
  rw [polynomial,conjTranspose_smul,smul_mul_smul_comm,gate_left,smul_smul]
  congr 1
  rw [← ofReal_pow (radius s x),radius,mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  simp only [star_def,map_add,conj_ofReal,conj_I]
  linear_combination (-(length x s:ℂ)^2)*I_mul_I

lemma polynomial_right (s : ℕ) (x : ℝ) : polynomial s x*(polynomial s x)ᴴ = ((radius s x:ℂ)^2) • 1 := by
  have hr : ((radius s x:ℂ)^2) ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr (radius_pos s x).ne')
  have h : (((radius s x:ℂ)^2)⁻¹ • (polynomial s x)ᴴ)*polynomial s x = 1 := by
    rw [smul_mul_assoc,polynomial_left,smul_smul,inv_mul_cancel₀ hr,one_smul]
  have h' := mul_eq_one_comm.mp h
  rw [mul_smul_comm] at h'
  rw [← h',smul_smul,mul_inv_cancel₀ hr,one_smul]

lemma gate_split (s : ℕ) (x : ℂ) : flatten (gate s x) = (x+I/2) • 1+I • flatten (pauli (Symmetric.spin s)) := by
  rw [gate,map_add,map_smul,map_smul,map_one]

lemma leading_pauli (s : ℕ) (c : ℂ) :
    Mixed.leading doublet (register s).T c = c • 1+I • flatten (pauli (Symmetric.spin s)) := by
  rw [Mixed.leading,flatten_pauli]

lemma norm_gate_zero (s : ℕ) : ‖flatten (gate s ((0:ℝ):ℂ))‖ = ((s:ℝ)+1)/2 := by
  have h := gate_left s 0
  have hn : ‖flatten (gate s ((0:ℝ):ℂ))‖^2 = (length 0 s)^2 := by
    rw [sq,← l2_opNorm_conjTranspose_mul_self,h,norm_smul,norm_one,mul_one,norm_pow,norm_real,
      Real.norm_eq_abs,abs_of_pos (length_pos 0 s)]
  rw [(sq_eq_sq₀ (norm_nonneg _) (length_pos 0 s).le).mp hn,length]
  rw [zero_pow two_ne_zero,zero_add,Real.sqrt_sq (by positivity)]

lemma norm_pauli (s : ℕ) : ‖flatten (pauli (Symmetric.spin s))‖ ≤ ((s:ℝ)+2)/2 := by
  have e : I • flatten (pauli (Symmetric.spin s)) = flatten (gate s ((0:ℝ):ℂ))-(I/2) • 1 := by
    rw [gate_split,ofReal_zero,zero_add]
    abel
  have h := norm_sub_le (flatten (gate s ((0:ℝ):ℂ))) ((I/2) • 1)
  rw [← e,norm_smul,norm_I,one_mul,norm_gate_zero,norm_smul,norm_one,norm_div,norm_I,Complex.norm_ofNat] at h
  linarith

lemma norm_letter (s : ℕ) (a : Fin 3) : ‖(register s).T a‖ ≤ (s:ℝ)+1 := by
  have h := Pair.norm_spin s a
  have h₂ : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [register_letter,norm_smul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt 2*‖Symmetric.spin s a‖ ≤ 2*(((s:ℝ)+1)/2) := mul_le_mul h₂ h (norm_nonneg _) (by norm_num)
    _ = _ := by ring

lemma brackets (s : ℕ) : Brackets algebra (register s).T := (register s).comm

lemma polynomial_simple (s : ℕ) : ScalarComm (Mixed.entries (polynomial s)) := by
  intro X hX
  have hp (i k : Fin 2) : Commute X (pauli (Symmetric.spin s) i k) := by
    have h := hX (0,i,k)
    have e : Mixed.entries (polynomial s) (0,i,k) = I • gate s ((0:ℝ):ℂ) i k := by
      change Mixed.entry i k (((((0:ℝ):ℂ)+I) • flatten (gate s ((0:ℝ):ℂ)))) = _
      rw [ofReal_zero,zero_add,map_smul]
      rfl
    have g : pauli (Symmetric.spin s) i k = -(I • gate s ((0:ℝ):ℂ) i k)-(1/2:ℂ) • (1:Block (Mat (SymIdx 2 s))) i k := by
      rw [gate,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,ofReal_zero,zero_add,smul_add,smul_smul,smul_smul,I_mul_I]
      have hI : I*(I/2) = -(1/2:ℂ) := by linear_combination (1/2:ℂ)*I_mul_I
      rw [hI]
      module
    rw [e] at h
    rw [g]
    refine h.neg_right.sub_right (Commute.smul_right ?_ _)
    rw [Matrix.one_apply]
    split_ifs
    · exact Commute.one_right X
    · exact Commute.zero_right X
  refine Symmetric.Rotation.spin_commutant fun a => ?_
  have h₀ := hp 0 1
  have h₁ := hp 1 0
  have h₂ := hp 0 0
  simp only [pauli,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h₀ h₁ h₂
  fin_cases a
  · have e : Symmetric.spin s 0 = (2:ℂ)⁻¹ • ((Symmetric.spin s 0-I • Symmetric.spin s 1)+
        (Symmetric.spin s 0+I • Symmetric.spin s 1)) := by module
    change Commute X (Symmetric.spin s 0)
    rw [e]
    exact (h₀.add_right h₁).smul_right _
  · have e : Symmetric.spin s 1 = (I*(2:ℂ)⁻¹) • ((Symmetric.spin s 0-I • Symmetric.spin s 1)-
        (Symmetric.spin s 0+I • Symmetric.spin s 1)) := by
      have hI : (I*(2:ℂ)⁻¹)*I = -(2:ℂ)⁻¹ := by linear_combination (2:ℂ)⁻¹*I_mul_I
      have hd : (Symmetric.spin s 0-I • Symmetric.spin s 1)-(Symmetric.spin s 0+I • Symmetric.spin s 1) =
          I • ((-2:ℂ) • Symmetric.spin s 1) := by module
      have hm (Y : Mat (SymIdx 2 s)) : (I*(2:ℂ)⁻¹) • (I • Y) = (-(2:ℂ)⁻¹) • Y := by rw [smul_smul,hI]
      rw [hd,hm]
      module
    change Commute X (Symmetric.spin s 1)
    rw [e]
    exact (h₀.sub_right h₁).smul_right _
  · exact h₂

/-- A spin register at a doublet. -/
def row (s : ℕ) : ScaledRow doublet (SymIdx 2 s) s 3 where
  L := polynomial s
  T := (register s).T
  herm := (register s).herm
  c := I*(3/2)
  expansion x := by
    rw [leading_pauli,polynomial,polynomial,gate_split,gate_split,ofReal_zero,zero_add]
    have hI : I*(I/2) = -(1/2:ℂ) := by linear_combination (1/2:ℂ)*I_mul_I
    simp only [smul_add,smul_smul,add_mul,mul_add]
    match_scalars <;> ring
  symmetry x a := by
    have h := (brackets s).leading_total (V:=doublet) ((x:ℂ)+I/2) a
    rw [leading_pauli,← gate_split] at h
    exact h.smul_left _
  unit x := ⟨_,polynomial_left s x,polynomial_right s x⟩
  simple := polynomial_simple s
  bracket := brackets s
  pos := by norm_num
  r := radius s
  r_pos := radius_pos s
  norm := polynomial_left s
  r_lower u := by
    have h₁ := (le_length u s).1
    have h₂ : |u| ≤ Real.sqrt (u^2+1) := Real.abs_le_sqrt (by linarith)
    calc u^2 = |u| * |u| := by rw [← sq,sq_abs]
      _ ≤ _ := mul_le_mul h₂ h₁ (abs_nonneg _) (Real.sqrt_nonneg _)
  r_upper hs u := by
    have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    have h₁ : Real.sqrt (u^2+1)^2 = u^2+1 := Real.sq_sqrt (by positivity)
    have h₂ := length_sq u s
    unfold radius
    nlinarith [sq_nonneg (Real.sqrt (u^2+1)-length u s),sq_nonneg ((s:ℝ)-1)]
  skew := by simp
  scalar_le hs := by
    have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    rw [norm_mul,norm_I,one_mul]
    norm_num
    linarith
  letter_le hs a := by
    have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    exact (norm_letter s a).trans (by linarith)
  linear_le hs := by
    have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    rw [leading_pauli]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_one,norm_mul,norm_I,one_mul,one_mul]
    have h := norm_pauli s
    norm_num
    linarith
  constant_le hs := by
    have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    rw [polynomial,norm_smul,norm_gate_zero,ofReal_zero,zero_add,norm_I,one_mul]
    nlinarith

theorem row_variance (s : ℕ) : (row s).variance = (s:ℝ)*(s+2)/6 := by
  have h₁ := (row s).trace_orth 0 0
  have h₂ := (register s).trace_orth 0 0
  rw [ite_eq_left rfl] at h₁ h₂
  have e := ofReal_injective (h₁.symm.trans h₂)
  rw [e]
  change (Real.sqrt 2)^2*((s:ℝ)*(s+(2:ℕ))/(2*(2:ℕ)*((2:ℕ)+1))) = _
  rw [Real.sq_sqrt (by norm_num)]
  push_cast
  ring

/-- The spin registers of all sizes, with their exchange matrices. -/
def rows : RowFamily doublet 3 where
  Carrier s := SymIdx 2 s
  finite _ := inferInstance
  decidable _ := inferInstance
  inhabited _ := inferInstance
  register := row
  positive := by
    change 0 < (Real.sqrt 2)^2*(1/(2*(2:ℕ)):ℝ)
    positivity
  variance s := by
    rw [row_variance]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  link := link
  link_left u s t := (link_unitary u s t).1
  link_right u s t := (link_unitary u s t).2
  link_total u s t a := by
    have h := (link_links u s t).total a
    change Commute (link u s t) (auxHom _ _ ((register s).T a)+siteHom _ _ ((register t).T a))
    rw [register_letter,register_letter,map_smul,map_smul,← smul_add]
    exact h.smul_right _
  link_cross u s t z := by
    have h := SpinPair.link_cross u s t (x:=((u*s+z:ℝ):ℂ)) (y:=((u*t+z:ℝ):ℂ)) (by push_cast; ring)
    change emb12 (link u s t)*emb13 (polynomial s (u*s+z))*emb23 (polynomial t (u*t+z)) =
      emb23 (polynomial t (u*t+z))*emb13 (polynomial s (u*s+z))*emb12 (link u s t)
    simp only [polynomial,emb13_smul,emb23_smul,mul_smul_comm,smul_mul_assoc,h]
    rw [smul_comm]

end Kpz.Yangian.Corrected.HalfSpin
