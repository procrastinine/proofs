module

public import Squeezing.HomogeneousAlgebraic

@[expose] public section

/-!
# Pauli matrices and polynomial exchange profiles
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

open Exchange GraphEnergy SpinTraces HybridCasimir OAT Relations

variable {N : ℕ}

theorem I_algebraic : Complex.I ∈ numbers :=
  (mem_algebraicClosure_iff').mpr (Complex.isIntegral_I ℚ)

theorem pauli_algebraic {A : Single} (h : Axis A) (i j : Bool) : A i j ∈ numbers := by
  rcases h with rfl | rfl | rfl <;> cases i <;> cases j <;>
    simp [X,Y,Z,OAT.sign,I_algebraic]

theorem local_algebraic {A : Single} (h : Axis A) (i : Fin N) :
    Computational (localOp A i) := by
  intro x y
  rw [localOp_apply]
  refine numbers.sum_mem fun b _ => numbers.mul_mem (pauli_algebraic h _ _) ?_
  change (Pi.single y (1:ℂ) : Config N → ℂ) (Function.update x i b) ∈ numbers
  rw [Pi.single_apply]
  split <;> simp

theorem site_algebraic {A : Single} (h : Axis A) (i : Fin N) :
    Pencil (fun _ => site A i) :=
  Pencil.constant_scale (by simp [numbers]) (Pencil.constant (local_algebraic h i))

theorem component_polynomial {P : ℝ → Mat N}
    (hp : ∀ i j, Poly (fun t => (P t i j:ℂ))) {A : Single} (ha : Axis A) :
    Pencil (fun t => component A (P t)) := by
  apply Pencil.sum
  intro i
  apply Pencil.sum
  intro j
  exact Pencil.scale (hp i j) ((site_algebraic ha i).times (site_algebraic ha j))

theorem z_polynomial (N : ℕ) : Pencil (fun _ => jz N) := by
  have h : jz N = ∑ i : Fin N, site Z i := by
    rw [z_halfSpin,halfSpin,CollectiveTraces.sumLocal,Finset.smul_sum]
    rfl
  rw [h]
  exact Pencil.sum (fun i => site_algebraic z_axis i)

theorem target_polynomial (N : ℕ) : Pencil (fun _ => target N) := by
  rw [show (fun _ : ℝ => target N) = (fun _ =>
    jz N*jz N-(((N:ℝ)/4:ℝ):ℂ) • (1:Op N)) by simp only [target,sq]]
  refine ((z_polynomial N).times (z_polynomial N)).minus
    (Pencil.constant_scale ?_ Pencil.one)
  push_cast
  exact numbers.div_mem (numbers.natCast_mem _) (by norm_num)

theorem bonds_polynomial {P R : ℝ → Mat N}
    (hp : ∀ i j, Poly (fun t => (P t i j:ℂ))) (hr : ∀ i j, Poly (fun t => (R t i j:ℂ))) :
    Pencil (fun t => bonds (P t) (R t)) := by
  have h := ((component_polynomial hp x_axis).plus (component_polynomial hp y_axis)).plus
    (component_polynomial hr z_axis)
  exact (Pencil.constant_scale (c:=((1/2:ℝ):ℂ)) (by norm_num;exact numbers.div_mem (by simp) (by norm_num)) h).negative

theorem marked_polynomial {A : ℝ → Op N} (ha : Pencil A) :
    Pencil (fun t => marked (A t) (target N)) :=
  ha.plus (Pencil.constant_scale I_algebraic (target_polynomial N))

end Squeezing.Homogeneous
