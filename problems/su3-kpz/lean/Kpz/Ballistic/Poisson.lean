import Kpz.ThermalCurrent.VertexQuadraticBlocks

/-!
# The Poisson equation for a mixture of contractions

Suppose the only fixed vectors of one of the terms in a convex
combination are constants, and every other term also fixes constants.
If that term has positive weight, the average has the same fixed vectors.
We need no gap estimate for the other eigenvalues. In particular, an
additive observable can be centered by subtracting its mean and adding
a difference of two bounded endpoint terms.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

namespace Poisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {T A : Module.End ℂ E} {p : ℝ} {x y : E}

lemma iterate_bound (h : ∀ z, ‖T z‖ ≤ ‖z‖) (z : E) (n : ℕ) :
    ‖(T^n) z‖ ≤ ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact (h _).trans ih

lemma obstruction (h : ∀ z, ‖T z‖ ≤ ‖z‖) (hp : 0 < p)
    (he : ‖x - (p:ℂ) • T x‖ ≤ (1-p)*‖x‖) (hy : x = y - T y) : x = 0 := by
  by_contra hn
  have hx := norm_pos_iff.mpr hn
  obtain ⟨f,hf,hfx⟩ := exists_dual_vector ℂ x hx.ne'
  have hb (z : E) : (f z).re ≤ ‖z‖ :=
    (Complex.re_le_norm _).trans ((f.le_opNorm z).trans (by rw [hf,one_mul]))
  have ht (n : ℕ) : ‖x‖ ≤ (f ((T^n) x)).re := by
    induction n with
    | zero => simp [hfx]
    | succ n ih =>
      have hu := (hb _).trans ((iterate_bound h (x - (p:ℂ) • T x) n).trans he)
      rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at hu
      rw [pow_succ,mul_apply_eq_comp]
      exact le_of_mul_le_mul_left (by linarith) hp
  have hh (n : ℕ) : (n:ℝ)*‖x‖ + (f ((T^n) y)).re ≤ (f y).re := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hv := ht n
      rw [hy,map_sub,map_sub,Complex.sub_re] at hv
      rw [← hy] at hv
      rw [pow_succ,mul_apply_eq_comp,Nat.cast_add,Nat.cast_one]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*‖y‖/‖x‖)
  have hu := (hb (-((T^n) y))).trans ((norm_neg _).le.trans (iterate_bound h y n))
  rw [map_neg,Complex.neg_re] at hu
  linarith [hh n,hb y,(div_lt_iff₀ hx).mp hn]

variable [FiniteDimensional ℂ E]

lemma decompose (h : ∀ z, ‖T z‖ ≤ ‖z‖) (x : E) :
    ∃ z y, T z = z ∧ x = z + (y - T y) := by
  let F : Module.End ℂ E := 1-T
  have he : F.range ⊓ F.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    obtain ⟨⟨y,rfl⟩,hk⟩ := Submodule.mem_inf.mp hu
    have hf : T (F y) = F y := (sub_eq_zero.mp (show F y - T (F y) = 0 from hk)).symm
    exact (Submodule.mem_bot _).mpr (obstruction h one_pos (by simp [hf]) (y:=y) rfl)
  have hs : F.range ⊔ F.ker = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hh := Submodule.finrank_sup_add_finrank_inf_eq F.range F.ker
    rw [he,finrank_bot,add_zero,F.finrank_range_add_finrank_ker] at hh
    exact hh
  obtain ⟨u,⟨y,rfl⟩,z,hz,hu⟩ := Submodule.mem_sup.mp
    (show x ∈ F.range ⊔ F.ker from hs.symm ▸ Submodule.mem_top)
  exact ⟨z,y,(sub_eq_zero.mp (show z - T z = 0 from hz)).symm,hu.symm.trans (add_comm _ _)⟩

lemma fixed (h : ∀ z, ‖T z‖ ≤ ‖z‖) (hp : 0 < p)
    (he : ∀ v, ‖A v - (p:ℂ) • T v‖ ≤ (1-p)*‖v‖)
    (ha : ∀ v, T v = v → A v = v) (hx : A x = x) : T x = x := by
  obtain ⟨z,y,hz,hy⟩ := decompose h x
  have hd := he (x-z)
  rw [map_sub,hx,ha z hz] at hd
  have h₁ := obstruction h hp hd (y:=y) (by rw [hy]; abel)
  rwa [sub_eq_zero.mp h₁]

end Poisson

end Kpz.Ballistic
