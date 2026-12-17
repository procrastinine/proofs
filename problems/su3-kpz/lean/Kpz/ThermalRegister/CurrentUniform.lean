import Kpz.ThermalRegister.CurrentAlphabet
import Kpz.ThermalCurrent.VertexQuadraticLetters
import Kpz.Yangian.QuadraticCost

/-!
# The scaled coefficients of a quadratic gate

The auxiliary alphabet consists of T divided by the width parameter
and J divided by its square. Uniform commutator bounds on this alphabet
control all entries of the leading and the constant coefficients.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalCurrent.Quadratic

variable {s : ℕ} {h u t C : ℝ} (P : Quadratic V α s h)

def alphabet (x : Bool × Fin N) : Mat α := P.letter x.1 x.2

lemma alphabet_herm (x : Bool × Fin N) : (alphabet P x)ᴴ = alphabet P x := by
  rcases x with ⟨i,a⟩
  cases i <;> simp [alphabet,letter,conjTranspose_smul,P.hermT,P.hermJ]

def uniform (C : ℝ) := ∀ i a, Symbol (alphabet P) (s:ℝ)⁻¹ (P.letter i a) C

lemma controlled [NeZero d] (hv : 0 < V.cT) (hh : 0 < h) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      {s : ℕ} (P : Quadratic V α s h), 1 ≤ s → uniform P C := by
  obtain ⟨C,hC,hc⟩ := control hv hh
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro α _ _ _ s P hs i a
  have he : 0 ≤ (s:ℝ)⁻¹ := by positivity
  apply Symbol.generator he (le_max_left _ _) (i,a)
  refine (Smooth.of_bounds (hc P hs i i i a a a).1 ?_ ?_).mono he (le_max_right _ _)
  · intro j
    rw [← div_eq_inv_mul]
    exact (hc P hs j.1 i i j.2 a a).2.1
  · intro j k
    rw [inv_pow,← div_eq_inv_mul]
    exact (hc P hs j.1 k.1 i j.2 k.2 a).2.2

def physical_size (V : Rep G (Fin d)) :=
  ‖fun a : Fin N × Fin d × Fin d => V.T a.1 a.2.1 a.2.2‖

lemma uniform.coupled [Nonempty α] (hp : uniform P C) (hc : 0 ≤ C) (i : Bool) :
    Entries (alphabet P) (s:ℝ)⁻¹ (Quadratic.coupling V (P.letter i))
      (N * (physical_size V * C)) := by
  have he : 0 ≤ (s:ℝ)⁻¹ := by positivity
  have hx (a : Fin N) : Entries (alphabet P) (s:ℝ)⁻¹ (P.letter i a ⊗ₖ V.T a)
      (physical_size V * C) := by
    intro j k
    rw [entry_kron]
    exact ((hp i a).smul _).mono he (mul_le_mul_of_nonneg_right
      (norm_le_pi_norm (fun a : Fin N × Fin d × Fin d => V.T a.1 a.2.1 a.2.2) (a,j,k)) hc)
  simpa only [Quadratic.coupling,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    Entries.sum univ he (fun a _ => hx a)

lemma scaled_first :
    P.scaled false = Quadratic.coupling V (P.letter false) +
      ((s:ℂ)⁻¹ * ((h:ℂ)/2)) • 1 := by
  simp only [scaled,W,shift,Quadratic.coupling,letter,Bool.false_eq_true,ite_false,
    smul_add,smul_smul,Finset.smul_sum,smul_kronecker]

lemma scaled_second :
    P.scaled true = Quadratic.coupling V (P.letter true) := by
  simp only [scaled,Y,Quadratic.coupling,letter,ite_true,Finset.smul_sum,smul_kronecker]

lemma c_le (hh : 0 < h) (hs : 1 ≤ s) :
    c s h ≤ size h * (s:ℝ)^2 := by
  have he := pow_le_pow_left₀ (width_pos s hh).le (width_le hh hs) 2
  rw [mul_pow] at he
  unfold c size
  linarith [width_sub_pos s hh,sq_nonneg (width s h)]

def linear_cost (V : Rep G (Fin d)) (h C : ℝ) := N * (physical_size V * C) + h/2

def even_cost (V : Rep G (Fin d)) (h C : ℝ) :=
  size h + (1/2) * (d * (4*linear_cost V h C*linear_cost V h C))

lemma linear_nonneg (V : Rep G (Fin d)) (hh : 0 < h) (hc : 0 ≤ C) :
    0 ≤ linear_cost V h C := by unfold linear_cost physical_size; positivity

lemma even_nonneg (V : Rep G (Fin d)) (hh : 0 < h) (hc : 0 ≤ C) :
    0 ≤ even_cost V h C := by
  have := linear_nonneg V hh hc
  unfold even_cost size
  positivity

variable [Nonempty α] {P}

lemma uniform.scaled (hp : uniform P C) (hc : 0 ≤ C) (hs : 1 ≤ s) (i : Bool) :
    Entries (alphabet P) (s:ℝ)⁻¹ (P.scaled i) (linear_cost V h C) := by
  have he : 0 ≤ (s:ℝ)⁻¹ := by positivity
  have hh := P.pos
  cases i
  · rw [scaled_first]
    refine ((hp.coupled P hc false).add ((Entries.one he).smul _)).mono he ?_
    rw [linear_cost,norm_mul,norm_inv,Complex.norm_natCast,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hh,Complex.norm_ofNat,mul_one]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
      (by exact_mod_cast hs)))
  · rw [scaled_second]
    exact (hp.coupled P hc true).mono he (le_add_of_nonneg_right (by positivity))

lemma uniform.even (hp : uniform P C) (hc : 0 ≤ C) (hs : 1 ≤ s) :
    Entries (alphabet P) (s:ℝ)⁻¹ P.even (even_cost V h C) := by
  have he : 0 ≤ (s:ℝ)⁻¹ := by positivity
  have hh := P.pos
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hx := hp.scaled hc hs false
  rw [even_eq,smul_smul]
  refine (((Entries.one he).smul _).sub ((hx.mul hx he).smul _)).mono he ?_
  rw [even_cost,norm_mul,norm_inv,norm_pow,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by unfold c; positivity : 0 ≤ c s h),mul_one,
    show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  apply add_le_add_left
  rw [inv_mul_le_iff₀ (by positivity : 0 < (s:ℝ)^2),mul_comm]
  exact c_le hh hs

end Kpz.ThermalRegister.Response

