import Kpz.YangianCorrected.DoubletString

/-!
# The gate of a doublet on the unit disc

The gate of a doublet is a polynomial of degree one in the rapidity
parameter. For large registers it is bounded on the unit disc, and it has a
bounded inverse there.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex
open Complex
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Fundamental.Braid Symmetric Axis Rotor
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Gate
variable {s : ℕ} {u : ℂ}

/-- The generator of the gate, as an operator on the register and the doublet. -/
def rate (s : ℕ) (u : ℂ) : PairM (SymIdx 2 s) (Fin 2) := flatten (Rotor.direction s u)

/-- The gate at the rapidity parameter z. -/
def gate (s : ℕ) (u z : ℂ) : PairM (SymIdx 2 s) (Fin 2) := 1+z•rate s u

/-- The trace and the determinant of the generator on its two eigenspaces. -/
def trace (s : ℕ) (u : ℂ) : ℂ := I*u/s
def det (s : ℕ) (u : ℂ) : ℂ := (((s:ℂ)+1)^2-u^2)/(4*s^2)

theorem rate_square (hs : 0 < s) (u : ℂ) : rate s u*rate s u = trace s u•rate s u-det s u•1 := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h := gate_square s
  have hd : Rotor.direction s u*Rotor.direction s u = trace s u•Rotor.direction s u-det s u•1 := by
    rw [Rotor.direction,trace,det]
    generalize pauli (Symmetric.spin s) = x at h ⊢
    simp only [smul_mul_assoc,mul_smul_comm,mul_add,add_mul,mul_one,one_mul,h]
    match_scalars <;> field_simp <;> ring_nf <;> simp only [I_sq] <;> ring
  have h' := congrArg flatten hd
  rwa [map_mul,map_sub,map_smul,map_smul,map_one] at h'

/-- The determinant of the gate. -/
def factor (s : ℕ) (u z : ℂ) : ℂ := 1+z*trace s u+z^2*det s u

/-- The inverse of the gate. -/
def inverse (s : ℕ) (u z : ℂ) : PairM (SymIdx 2 s) (Fin 2) :=
  (factor s u z)⁻¹•((1+z*trace s u)•1-z•rate s u)

theorem inverse_mul (hs : 0 < s) {z : ℂ} (hz : factor s u z ≠ 0) :
    inverse s u z*gate s u z = 1 ∧ gate s u z*inverse s u z = 1 := by
  have h := rate_square hs u
  constructor
  · rw [inverse,gate]
    simp only [smul_mul_assoc,mul_smul_comm,mul_add,mul_one,sub_mul,one_mul,h,smul_sub,smul_smul]
    rw [factor] at hz ⊢
    match_scalars <;> field_simp <;> ring
  · rw [inverse,gate]
    simp only [smul_mul_assoc,mul_smul_comm,mul_sub,mul_one,add_mul,one_mul,h,smul_sub,smul_smul]
    rw [factor] at hz ⊢
    match_scalars <;> field_simp <;> ring

/-- The two eigenvalues of the exchange of the register and the doublet. -/
theorem pauli_size (s : ℕ) :
    ‖flatten (pauli (Symmetric.spin s))+(1/2:ℂ)•1‖ ≤ ((s:ℝ)+1)/2 := by
  let X : PairM (SymIdx 2 s) (Fin 2) := flatten (pauli (Symmetric.spin s))+(1/2:ℂ)•1
  have hp : (pauli (Symmetric.spin s))ᴴ = pauli (Symmetric.spin s) := by
    ext i j : 1
    rw [conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [pauli,star_eq_conjTranspose,spin_hermitian,sub_eq_add_neg]
  have hX : Xᴴ = X := by
    simp only [X,conjTranspose_add,conjTranspose_smul,conjTranspose_one,← flatten_adjoint,hp]
    congr 2
    simp
  have hs : X*X = ((((s:ℝ)+1)/2)^2 : ℝ)•(1 : PairM (SymIdx 2 s) (Fin 2)) := by
    have h := congrArg flatten (gate_square s)
    rw [map_mul,map_sub,map_smul,map_one] at h
    simp only [X,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,h]
    rw [← Complex.coe_smul]
    push_cast
    match_scalars <;> ring
  have h₀ : (0:ℝ) ≤ ((s:ℝ)+1)/2 := by positivity
  have h := CStarRing.norm_star_mul_self (x:=X)
  rw [star_eq_conjTranspose,hX,hs,norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  change ‖X‖ ≤ _
  nlinarith [norm_nonneg X]

/-- Registers that are large compared with the rapidity. -/
structure Large (s : ℕ) (u : ℂ) : Prop where
  ten : 10 ≤ s
  rapidity : 10*‖u‖ ≤ s

theorem eventually_large (u : ℂ) : ∀ᶠ s : ℕ in Filter.atTop, Large s u := by
  filter_upwards [Filter.eventually_ge_atTop 10,
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (10*‖u‖))] with s h₁ h₂
  exact ⟨h₁,h₂⟩

theorem Large.pos (h : Large s u) : 0 < s := by have := h.ten; omega

theorem Large.rate_le (h : Large s u) : ‖rate s u‖ ≤ 1 := by
  have hs : (0:ℝ) < s := by exact_mod_cast h.pos
  have h₁₀ : (10:ℝ) ≤ s := by exact_mod_cast h.ten
  have he : rate s u = ((s:ℂ)⁻¹*I)•((u/2)•1+(flatten (pauli (Symmetric.spin s))+(1/2:ℂ)•1)) := by
    rw [rate,Rotor.direction,map_smul,map_add,map_smul,map_one]
    congr 1
    module
  have h₂ : ‖(u/2)•(1 : PairM (SymIdx 2 s) (Fin 2))‖ = ‖u‖/2 := by
    rw [norm_smul,norm_one,mul_one,norm_div,Complex.norm_ofNat]
  rw [he,norm_smul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_I,mul_one]
  have h₃ := (norm_add_le ((u/2)•(1 : PairM (SymIdx 2 s) (Fin 2))) _).trans
    (add_le_add h₂.le (pauli_size s))
  calc _ ≤ (s:ℝ)⁻¹*(‖u‖/2+((s:ℝ)+1)/2) := by gcongr
    _ ≤ (s:ℝ)⁻¹*s := by
      have := h.rapidity
      gcongr
      linarith
    _ = 1 := inv_mul_cancel₀ hs.ne'

theorem Large.gate_le (h : Large s u) {z : ℂ} (hz : ‖z‖ < 1) : ‖gate s u z‖ ≤ 2 := by
  have h₁ : ‖z•rate s u‖ ≤ 1 := by
    rw [norm_smul]
    exact mul_le_one₀ hz.le (norm_nonneg _) h.rate_le
  have := norm_add_le (1 : PairM (SymIdx 2 s) (Fin 2)) (z•rate s u)
  rw [norm_one] at this
  rw [gate]
  linarith

theorem Large.trace_le (h : Large s u) : ‖trace s u‖ ≤ 1/10 := by
  have hs : (0:ℝ) < s := by exact_mod_cast h.pos
  rw [trace,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_natCast,div_le_div_iff₀ hs (by norm_num)]
  linarith [h.rapidity]

theorem Large.det_le (h : Large s u) : ‖det s u‖ ≤ 2/5 := by
  have hs : (0:ℝ) < s := by exact_mod_cast h.pos
  have h₁₀ : (10:ℝ) ≤ s := by exact_mod_cast h.ten
  have hr := h.rapidity
  have hu := norm_nonneg u
  have h₁ : ‖((s:ℂ)+1)^2-u^2‖ ≤ ((s:ℝ)+1)^2+‖u‖^2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow]
    have : ‖(s:ℂ)+1‖ = (s:ℝ)+1 := by
      have := Complex.norm_natCast (s+1)
      push_cast at this
      exact this
    rw [this]
  rw [det,norm_div,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_natCast,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem Large.factor_ge (h : Large s u) {z : ℂ} (hz : ‖z‖ < 1) : 1/2 ≤ ‖factor s u z‖ := by
  have h₁ : ‖z*trace s u‖ ≤ 1/10 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans h.trace_le
  have h₂ : ‖z^2*det s u‖ ≤ 2/5 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)).trans h.det_le
  have h₃ : (1:ℂ) = factor s u z-z*trace s u-z^2*det s u := by rw [factor]; ring
  have h₄ := (norm_sub_le (factor s u z-z*trace s u) (z^2*det s u)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  rw [← h₃,norm_one] at h₄
  linarith

theorem Large.factor_ne (h : Large s u) {z : ℂ} (hz : ‖z‖ < 1) : factor s u z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h.factor_ge hz))

theorem Large.inverse_le (h : Large s u) {z : ℂ} (hz : ‖z‖ < 1) : ‖inverse s u z‖ ≤ 5 := by
  have h₁ : ‖(1+z*trace s u)•(1 : PairM (SymIdx 2 s) (Fin 2))-z•rate s u‖ ≤ 5/2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_one,mul_one,norm_smul]
    have a := norm_add_le (1:ℂ) (z*trace s u)
    rw [norm_one,norm_mul] at a
    have b := mul_le_mul hz.le h.trace_le (norm_nonneg _) zero_le_one
    have c := mul_le_mul hz.le h.rate_le (norm_nonneg _) zero_le_one
    linarith
  have h₂ : ‖factor s u z‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) (h.factor_ge hz)) (by norm_num)]
    linarith [h.factor_ge hz]
  rw [inverse,norm_smul,norm_inv]
  calc _ ≤ (2:ℝ)*(5/2) := by gcongr
    _ = 5 := by norm_num

theorem Large.inverse_differentiable (h : Large s u) :
    DifferentiableOn ℂ (inverse s u) (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  have hf : DifferentiableAt ℂ (factor s u) z := by unfold factor; fun_prop
  have hn : DifferentiableAt ℂ (fun z => (1+z*trace s u)•(1 : PairM (SymIdx 2 s) (Fin 2))-z•rate s u) z := by
    fun_prop
  exact ((hf.inv (h.factor_ne hz)).smul hn).differentiableWithinAt

theorem gate_jet {m : ℕ} (hm : 1 ≤ m) (s : ℕ) (u : ℂ) :
    Jet m (gate s u) (PowerSeries.map (flatten (α:=SymIdx 2 s)).toRingHom (line s u)) := by
  have he : gate s u = jetSum m (PowerSeries.map (flatten (α:=SymIdx 2 s)).toRingHom (line s u)) := by
    funext z
    have hc (n : ℕ) : PowerSeries.coeff n (PowerSeries.map (flatten (α:=SymIdx 2 s)).toRingHom (line s u)) =
        if n = 0 then 1 else if n = 1 then rate s u else 0 := by
      rw [PowerSeries.coeff_map,line,map_add,PowerSeries.coeff_one]
      match n with
      | 0 => simp
      | 1 => simp [PowerSeries.coeff_X,rate]
      | n+2 => simp [PowerSeries.coeff_X]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [jetSum,Doublet.trunc,Finset.sum_congr rfl fun n _ => by rw [hc n],add_comm 1 k,Finset.sum_range_succ',
      Finset.sum_range_succ',Finset.sum_eq_zero fun n _ => by simp]
    simp [gate,add_comm]
  rw [he]
  refine ⟨(Jet.jetSum_continuous m _).continuousAt,?_⟩
  simp only [sub_self]
  exact Asymptotics.isLittleO_zero _ _

end Gate
end Kpz.Yangian.Corrected
