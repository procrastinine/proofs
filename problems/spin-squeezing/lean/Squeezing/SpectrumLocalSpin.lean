module

public import Squeezing.SpectrumLocalSpeed
public import Squeezing.FieldGroundPlanarBonds

@[expose] public section

/-!
# Decomposing the corrected spin into terms on at most three sites
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs
open scoped InnerProductSpace
variable {N : ℕ} {r β m : ℝ}

namespace Spin

open Radius

open Ward FieldGround.Layers SpinTraces HybridCasimir CollectiveTraces OAT

theorem pauli {A : Single} (ha : Pauli A) (N : ℕ) :
    Expansion (halfSpin N A) 1 (1/2) (1/2*N) := by
  rw [halfSpin,sumLocal,Finset.smul_sum]
  apply Expansion.of_site _ (fun i => {i}) (fun i =>
    .smul _ (.site _ (Finset.mem_singleton_self _))) (by simp)
    (fun _ => Finset.singleton_nonempty _) (by norm_num)
  intro x
  simp only [Finset.mem_singleton,Finset.sum_ite_eq,Finset.mem_univ,ite_true,norm_smul]
  norm_num
  linarith only [(ha x).2]

theorem bare_local (N : ℕ) (c : ℂ) (hc : ‖c‖ = 1) :
    Expansion (jx N+c • jy N) 1 1 (N:ℝ) := by
  rw [x_halfSpin,jy,y_halfSpin]
  have h := (pauli x_pauli N).add ((pauli y_pauli N).smul c)
  rw [hc] at h
  exact h.grow le_rfl (by norm_num) (by linarith)

theorem plane_local (hn : 0 < N) (hm : 0 < m) :
    Average (plane N m) 1 m⁻¹ N ∧ Average (star (plane N m)) 1 m⁻¹ N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hh (c : ℂ) (hc : ‖c‖ = 1) :
      Average ((((m*N:ℝ):ℂ)⁻¹) • (jx N+c • jy N)) 1 m⁻¹ N := by
    apply ((bare_local N c hc).smul _).grow le_rfl
    · rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact le_of_eq (by field_simp)
    · rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact le_of_eq (by field_simp)
  refine ⟨hh _ Complex.norm_I,?_⟩
  rw [plane,star_const,bare_star,Complex.star_def,map_inv₀,Complex.conj_ofReal,
    sub_eq_add_neg,←scalar_neg]
  exact hh _ (by simp)

variable {C V : ℝ} {Z : Op N}

def correctedBudget (C : ℝ) := C + ‖(2:ℂ)⁻¹‖*(C+2*C*(2*C*C))

theorem correction {k : ℕ} (a : Average Z k C V) (b : Average (star Z) k C V)
    (hv : 0 < V) : Average (correct Z) (k+(k+k)) (correctedBudget C) V := by
  have he : correct Z = Z + ((2:ℂ)⁻¹) • (Z-Z*(star Z*Z)) := by
    rw [correct,factor,mul_add,mul_one,smul_right,mul_sub,mul_one]
  have hc := a.mul (b.mul a)
  have hh := hc.smul (-1:ℂ)
  rw [scalar_neg,one_smul,norm_neg,norm_one,one_mul] at hh
  have ha := a.larger (l:=k+(k+k)) (by omega) le_rfl hv
  rw [he,sub_eq_add_neg]
  exact ha.add ((ha.add hh).smul _)

theorem adjoint_correct (Z : Op N) : star (correct Z) = correct (star Z) := by
  rw [correct,star_mul,factor_star (by simp),correct,←factor_push,star_star]

theorem corrected_local (hn : 0 < N) (hm : 0 < m) :
    Average (correct (plane N m)) 3 (correctedBudget m⁻¹) N ∧
    Average (star (correct (plane N m))) 3 (correctedBudget m⁻¹) N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  obtain ⟨a,b⟩ := plane_local hn hm
  rw [adjoint_correct]
  exact ⟨correction a b hN,correction b (by rw [star_star];exact a) hN⟩

end Spin

end Squeezing.RotationSpectrum
