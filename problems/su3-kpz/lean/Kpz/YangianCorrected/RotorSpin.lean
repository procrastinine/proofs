import Kpz.YangianCorrected.RotorProduct

/-!
# The rotation given by one spin

The rational gate between a doublet and a register of spin s/2, at a real
rapidity x, is a rotation whose small number is the inverse of the length
of the vector formed by the rapidity and the spin.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open Complex
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Pencil Symmetric Symmetric.Pair
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Rotor

/-- The product of the Pauli matrices with a spin. -/
def pauli {A : Type*} [Ring A] [Algebra ℂ A] (T : Cartesian A) : Block A :=
  !![T 2,T 0-I • T 1;T 0+I • T 1,-T 2]

section Algebra
variable {A : Type*} [Ring A] [Algebra ℂ A] {T : Cartesian A} (v : Cartesian.Vector T T)
include v

theorem pauli_square : pauli T*pauli T = Fundamental.scalar (∑ a, T a*T a)-pauli T := by
  have h₁ : T 0*T 1 = T 1*T 0+I • T 2 := sub_eq_iff_eq_add'.mp v.xy
  have h₂ : T 1*T 2 = T 2*T 1+I • T 0 := sub_eq_iff_eq_add'.mp v.yz
  have h₃ : T 2*T 0 = T 0*T 2+I • T 1 := sub_eq_iff_eq_add'.mp v.zx
  have hI (x : A) : I • I • x = -x := by rw [smul_smul,I_mul_I,neg_one_smul]
  ext i j
  rw [Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_two,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · change T 2*T 2+(T 0-I • T 1)*(T 0+I • T 1) = T 0*T 0+T 1*T 1+T 2*T 2-T 2
    simp only [mul_add,sub_mul,smul_mul_assoc,mul_smul_comm,h₁,smul_add,smul_sub,smul_neg,hI]
    abel
  · change T 2*(T 0-I • T 1)+(T 0-I • T 1)*-T 2 = 0-(T 0-I • T 1)
    simp only [mul_sub,mul_neg,sub_mul,smul_mul_assoc,mul_smul_comm,h₂,h₃,smul_add,smul_sub,smul_neg,hI]
    abel
  · change (T 0+I • T 1)*T 2+-T 2*(T 0+I • T 1) = 0-(T 0+I • T 1)
    simp only [mul_add,neg_mul,add_mul,smul_mul_assoc,mul_smul_comm,h₂,h₃,smul_add,smul_sub,smul_neg,hI]
    abel
  · change (T 0+I • T 1)*(T 0-I • T 1)+-T 2*-T 2 = T 0*T 0+T 1*T 1+T 2*T 2-(-T 2)
    simp only [neg_mul_neg,mul_sub,add_mul,smul_mul_assoc,mul_smul_comm,h₁,smul_add,smul_sub,smul_neg,hI]
    abel

theorem pauli_lie (i j k l : Fin 2) : ⁅pauli T i j,pauli T k l⁆ =
    (if i = l then pauli T k j else 0)-(if k = j then pauli T i l else 0) := by
  have h₁ := v.xy
  have h₂ := v.yz
  have h₃ := v.zx
  have h₁' := v.yx
  have h₂' := v.zy
  have h₃' := v.xz
  have hI (x : A) : I • I • x = -x := by rw [smul_smul,I_mul_I,neg_one_smul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pauli,v.xx,v.yy,v.zz,h₁,h₂,h₃,h₁',h₂',h₃',hI,sub_lie,lie_sub,add_lie,lie_add,smul_lie,lie_smul] <;>
    abel

end Algebra
/-- The length of the vector of rapidity and spin. -/
def length (x : ℝ) (s : ℕ) : ℝ := Real.sqrt (x^2+(((s:ℝ)+1)/2)^2)

theorem length_sq (x : ℝ) (s : ℕ) : length x s^2 = x^2+(((s:ℝ)+1)/2)^2 :=
  Real.sq_sqrt (by positivity)

theorem length_pos (x : ℝ) (s : ℕ) : 0 < length x s := Real.sqrt_pos.mpr (by positivity)

theorem le_length (x : ℝ) (s : ℕ) : |x| ≤ length x s ∧ ((s:ℝ)+1)/2 ≤ length x s := by
  have h := length_sq x s
  have hp := length_pos x s
  constructor
  · exact abs_le_of_sq_le_sq (by nlinarith) hp.le
  · exact (sq_le_sq₀ (by positivity) hp.le).mp (by nlinarith [sq_nonneg x])

/-- The unnormalized gate at a complex rapidity. -/
def gate (s : ℕ) (u : ℂ) : Block (Mat (SymIdx 2 s)) := (u+I/2)•1+I•pauli (spin s)

theorem gate_square (s : ℕ) : pauli (spin s)*pauli (spin s) =
    ((s:ℂ)*(s+2)/4)•1-pauli (spin s) := by
  rw [pauli_square (vector s),casimir]
  congr 1
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Fundamental.scalar]

theorem gate_sharp (s : ℕ) (u : ℂ) : sharp (gate s u) = (u+I/2)•1-I•pauli (spin s) := by
  have h : sharp (pauli (spin s)) = -pauli (spin s) := by
    ext i j : 1
    rw [sharp_apply]
    fin_cases i <;> fin_cases j <;> simp [pauli]
  rw [gate,sharp_add,sharp_smul,sharp_smul,sharp_one,h,smul_neg,sub_eq_add_neg]

theorem gate_cross (s : ℕ) (u : ℂ) :
    sharp (gate s (u-I))*gate s u = (u^2+(((s:ℂ)+1)/2)^2)•1 := by
  rw [gate_sharp,gate]
  simp only [sub_mul,mul_add,smul_mul_smul_comm,one_mul,mul_one,gate_square,smul_sub,smul_smul,I_mul_I]
  match_scalars <;> ring_nf <;> simp <;> ring

theorem gate_adjoint (s : ℕ) (x : ℝ) : (gate s x)ᴴ = sharp (gate s (x-I)) := by
  have h : (pauli (spin s))ᴴ = pauli (spin s) := by
    ext i j : 1
    rw [conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [pauli,star_eq_conjTranspose,spin_hermitian,sub_eq_add_neg]
  rw [gate_sharp,gate,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,conjTranspose_one,h]
  have e : star ((x:ℂ)+I/2) = (x:ℂ)-I+I/2 := by
    apply Complex.ext <;> simp <;> ring
  rw [e,star_def,conj_I,neg_smul]
  abel

theorem gate_exchange (s : ℕ) (u v : ℂ) (i j k l : Fin 2) :
    (u-v)•⁅gate s u i j,gate s v k l⁆ =
      I•(gate s v k j*gate s u i l-gate s u k j*gate s v i l) := by
  have e (w : ℂ) (a b : Fin 2) : gate s w a b =
      (if a = b then w+I/2 else 0)•1+I•pauli (spin s) a b := by
    rw [gate,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply]
    split_ifs <;> simp
  have h : ⁅gate s u i j,gate s v k l⁆ = -⁅pauli (spin s) i j,pauli (spin s) k l⁆ := by
    simp only [e,Ring.lie_def,add_mul,mul_add,smul_mul_smul_comm,one_mul,mul_one,I_mul_I]
    module
  rw [h,pauli_lie (vector s)]
  simp only [e,add_mul,mul_add,smul_mul_smul_comm,one_mul,mul_one,I_mul_I]
  by_cases h₁ : i = l <;> by_cases h₂ : k = j <;> simp only [h₁,h₂,ite_true,ite_false] <;>
    match_scalars <;> ring_nf <;> simp <;> ring

/-- The coefficients of the gate as a polynomial in the shift. -/
def layer (x : ℝ) (s : ℕ) : ℕ → Block (Mat (SymIdx 2 s))
  | 0 => ((length x s:ℂ)⁻¹)•gate s x
  | 1 => ((length x s:ℂ)⁻¹)•1
  | _ => 0

theorem layer_value (x : ℝ) (s : ℕ) (w : ℂ) :
    value (layer x s) 1 w = ((length x s:ℂ)⁻¹)•gate s (x+w) := by
  rw [value,Finset.sum_range_succ,Finset.sum_range_one,pow_zero,one_smul,pow_one,layer,layer,gate,gate]
  module

theorem layer_unit (x : ℝ) (s : ℕ) : (flatten (layer x s 0))ᴴ*flatten (layer x s 0) = 1 := by
  have h : (length x s:ℂ) ≠ 0 := by exact_mod_cast (length_pos x s).ne'
  have hc := gate_cross s x
  rw [← gate_adjoint] at hc
  have hl : ((x:ℂ)^2+(((s:ℂ)+1)/2)^2) = (length x s:ℂ)^2 := by
    have h' := congrArg (fun r : ℝ => (r:ℂ)) (length_sq x s)
    push_cast at h'
    exact h'.symm
  rw [← flatten_adjoint,← map_mul,layer,conjTranspose_smul,smul_mul_smul_comm,hc,smul_smul,hl]
  have : star ((length x s:ℂ)⁻¹)*(length x s:ℂ)⁻¹*(length x s:ℂ)^2 = 1 := by
    rw [star_def,map_inv₀,conj_ofReal]
    field_simp
  rw [this,one_smul,map_one]

theorem norm_of_unit {ι : Type} [Fintype ι] [DecidableEq ι] {A : Mat ι} (h : Aᴴ*A = 1) : ‖A‖ ≤ 1 := by
  have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [h] at h₁
  have h₂ : ‖(1:Mat ι)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty ι with hi | hi
    · rw [Subsingleton.elim (1:Mat ι) 0,norm_zero]
      exact zero_le_one
    · exact norm_one.le
  nlinarith [norm_nonneg A]

theorem place_entries {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (X : Block (Mat α)) (p : Fin 2) :
    thA (r:=2) p (flatten X) = ∑ i, ∑ j, auxHom α (Cfg 2 2) (X i j)*
      thA (r:=2) p (siteHom α (Fin 2) (Matrix.single i j 1)) := by
  have h := Kpz.Profile.Scatter.flatten_expansion (ι:=α) (d:=Fin 2) X
  change flatten X = _ at h
  rw [h]
  simp only [map_sum,map_mul,thA_aux]

/-- Commutators of the entries bound the commutator of two placements. -/
theorem place_bracket {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (X : Block (Mat α)) {c : ℝ}
    (h : ∀ i j k l, ‖⁅X i j,X k l⁆‖ ≤ c) :
    ‖⁅thA (r:=2) 0 (flatten X),thA (r:=2) 1 (flatten X)⁆‖ ≤ 16*c := by
  have hs (p : Fin 2) (i j : Fin 2) :
      ‖thA (r:=2) p (siteHom α (Fin 2) (Matrix.single i j (1:ℂ)))‖ ≤ 1 :=
    (place_norm p _).trans ((norm_siteHom α _).trans (norm_eu_le i j))
  have hc (M : Mat α) (p i j : Fin 2) :
      Commute (auxHom α (Cfg 2 2) M) (thA (r:=2) p (siteHom α (Fin 2) (Matrix.single i j (1:ℂ)))) := by
    rw [thA_site]
    exact aux_site_comm _ _
  have hd (i j k l : Fin 2) : Commute (thA (r:=2) 0 (siteHom α (Fin 2) (Matrix.single i j (1:ℂ))))
      (thA (r:=2) 1 (siteHom α (Fin 2) (Matrix.single k l (1:ℂ)))) := by
    rw [thA_site,thA_site]
    exact Commute.map (loc_comm zero_ne_one _ _) _
  have e : ⁅thA (r:=2) 0 (flatten X),thA (r:=2) 1 (flatten X)⁆ =
      ∑ i, ∑ j, ∑ k, ∑ l, auxHom α (Cfg 2 2) ⁅X i j,X k l⁆*
        (thA (r:=2) 0 (siteHom α (Fin 2) (Matrix.single i j 1))*
          thA (r:=2) 1 (siteHom α (Fin 2) (Matrix.single k l 1))) := by
    rw [place_entries,place_entries]
    simp only [sum_lie]
    simp only [lie_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [commutator_product (hc (X k l) 0 i j) (hc (X i j) 1 k l),(hd i j k l).lie_eq,mul_zero,add_zero]
    simp only [Ring.lie_def,map_sub,map_mul]
  have hb (i j k l : Fin 2) : ‖auxHom α (Cfg 2 2) ⁅X i j,X k l⁆*
        (thA (r:=2) 0 (siteHom α (Fin 2) (Matrix.single i j (1:ℂ)))*
          thA (r:=2) 1 (siteHom α (Fin 2) (Matrix.single k l (1:ℂ))))‖ ≤ c := by
    refine (norm_mul_le _ _).trans ?_
    have h₁ := (norm_aux (β:=Cfg 2 2) ⁅X i j,X k l⁆).trans (h i j k l)
    have h₂ := (norm_mul_le _ _).trans (mul_le_mul (hs 0 i j) (hs 1 k l) (norm_nonneg _) zero_le_one)
    calc _ ≤ c*(1*1) := mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
      _ = c := by ring
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hb i j k l)))).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith

theorem pauli_norm (s : ℕ) (i j : Fin 2) : ‖pauli (spin s) i j‖ ≤ s+1 := by
  have h := norm_spin s
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have hI : ‖I•spin s 1‖ ≤ ((s:ℝ)+1)/2 := by
    rw [norm_smul,norm_I,one_mul]
    exact h 1
  fin_cases i <;> fin_cases j
  · exact (h 2).trans (by linarith)
  · exact (norm_sub_le _ _).trans ((add_le_add (h 0) hI).trans (by linarith))
  · exact (norm_add_le _ _).trans ((add_le_add (h 0) hI).trans (by linarith))
  · exact (norm_neg _).trans_le ((h 2).trans (by linarith))

theorem layer_commutator (x : ℝ) (s : ℕ) :
    ‖⁅thA (r:=2) 0 (flatten (layer x s 0)),thA (r:=2) 1 (flatten (layer x s 0))⁆‖ ≤
      64*(length x s)⁻¹ := by
  have hp := length_pos x s
  have hl := (le_length x s).2
  have h (i j k l : Fin 2) : ‖⁅layer x s 0 i j,layer x s 0 k l⁆‖ ≤ 4*(length x s)⁻¹ := by
    have e : ⁅layer x s 0 i j,layer x s 0 k l⁆ =
        (-((length x s:ℂ)⁻¹*(length x s:ℂ)⁻¹))•⁅pauli (spin s) i j,pauli (spin s) k l⁆ := by
      have e' (a b : Fin 2) : layer x s 0 a b = ((length x s:ℂ)⁻¹)•
          ((if a = b then (x:ℂ)+I/2 else 0)•1+I•pauli (spin s) a b) := by
        rw [layer,gate,Matrix.smul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply]
        split_ifs <;> simp
      simp only [e',Ring.lie_def,smul_mul_smul_comm,add_mul,mul_add,one_mul,mul_one,I_mul_I]
      module
    rw [e,norm_smul,norm_neg,norm_mul,norm_inv,Complex.norm_of_nonneg hp.le,pauli_lie (vector s)]
    have hb : ‖(if i = l then pauli (spin s) k j else 0)-(if k = j then pauli (spin s) i l else 0)‖ ≤
        4*length x s := by
      refine (norm_sub_le _ _).trans ?_
      have h₁ := pauli_norm s k j
      have h₂ := pauli_norm s i l
      split_ifs <;> (try simp only [norm_zero]) <;> linarith
    calc _ ≤ (length x s)⁻¹*(length x s)⁻¹*(4*length x s) := by gcongr
      _ = _ := by field_simp
  exact (place_bracket _ h).trans_eq (by ring)

/-- One register as a rotation. -/
def single (x : ℝ) (s : ℕ) : Rotor (SymIdx 2 s) 64 (length x s)⁻¹ where
  degree := 1
  coefficient := layer x s
  scale w := (((x:ℂ)+w)^2+(((s:ℂ)+1)/2)^2)/(length x s:ℂ)^2
  decay n := by
    have hp := length_pos x s
    rcases n with _ | _ | n
    · simpa using norm_of_unit (layer_unit x s)
    · rw [layer,map_smul,map_one,norm_smul,norm_inv,Complex.norm_of_nonneg hp.le,Nat.factorial_one,
        Nat.cast_one,div_one,pow_one]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hp.le)
        (norm_of_unit (by rw [conjTranspose_one,Matrix.one_mul]))
    · change ‖flatten (0 : Block (Mat (SymIdx 2 s)))‖ ≤ _
      rw [map_zero,norm_zero]
      positivity
  unit := layer_unit x s
  exchange v w i j k l := by
    have h := gate_exchange s ((x:ℂ)+v) ((x:ℂ)+w) i j k l
    rw [add_sub_add_left_eq_sub] at h
    rw [layer_value,layer_value]
    simp only [Matrix.smul_apply,Ring.lie_def,smul_mul_smul_comm] at h ⊢
    rw [← smul_sub,← smul_sub,smul_comm,h,smul_comm]
  crossing w := by
    rw [layer_value,layer_value,sharp_smul,smul_mul_smul_comm,← add_sub_assoc,gate_cross,smul_smul]
    congr 1
    field_simp
  scale_near w := by
    have hp := length_pos x s
    have hx := (le_length x s).1
    have hl := congrArg (fun r : ℝ => (r:ℂ)) (length_sq x s)
    push_cast at hl
    have h₀ : (length x s:ℂ)^2 ≠ 0 := by
      have : (length x s:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      exact pow_ne_zero 2 this
    have e : (((x:ℂ)+w)^2+(((s:ℂ)+1)/2)^2)/(length x s:ℂ)^2-1 =
        (2*x*w+w^2)/(length x s:ℂ)^2 := by
      rw [div_sub_one h₀]
      congr 1
      rw [hl]
      ring
    have hb : ‖(2*x*w+w^2)/(length x s:ℂ)^2‖ ≤
        2*((length x s)⁻¹*‖w‖)+((length x s)⁻¹*‖w‖)^2 := by
      rw [norm_div,norm_pow,Complex.norm_of_nonneg hp.le]
      have h₁ : ‖2*(x:ℂ)*w+w^2‖ ≤ 2*length x s*‖w‖+‖w‖^2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
        gcongr
      calc _ ≤ (2*length x s*‖w‖+‖w‖^2)/(length x s)^2 := by gcongr
        _ = _ := by field_simp
    rw [e]
    refine hb.trans ?_
    have hy : 0 ≤ (length x s)⁻¹*‖w‖ := by positivity
    have hz : 0 ≤ (length x s)⁻¹ := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg
      (show 0 ≤ 64*(length x s)⁻¹*(1+‖w‖) by positivity)
    nlinarith
  commutator := layer_commutator x s

theorem single_at (x : ℝ) (s : ℕ) (w : ℂ) :
    (single x s).at' w = ((length x s:ℂ)⁻¹)•gate s (x+w) := layer_value x s w

/-- Two sets of registers together. -/
def combine {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {K δ δ' : ℝ} (G : Rotor α K δ) (H : Rotor β K δ') (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    Rotor (α × β) K (δ+δ') :=
  (G.lift (Laurent.auxStar α β)).mul (H.lift (Laurent.siteStar α β))
    (fun _ _ _ _ _ _ => aux_site_comm _ _) hδ hδ'

end Rotor
end Kpz.Yangian.Corrected
