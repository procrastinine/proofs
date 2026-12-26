import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Polynomial solutions of a linear pencil

Let A and B be linear maps between finite-dimensional spaces. If the equation
(uA+B)X = 0 has a formal solution in powers of 1/u, a combination of its
shifts terminates and gives a polynomial solution. One of least degree has no
common zero. If its coefficients are operators and the leading one is the
identity, a polynomial of positive degree is singular at some u.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Pencil
open Finset

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- The value of a polynomial with coefficients in a vector space. -/
def value (c : ℕ → E) (k : ℕ) (u : ℂ) : E := ∑ n ∈ range (k+1), u^n • c n

theorem value_succ (c : ℕ → E) (k : ℕ) (u : ℂ) :
    value c (k+1) u = value c k u + u^(k+1) • c (k+1) := Finset.sum_range_succ _ _

/-- A polynomial map that vanishes outside one point vanishes. -/
theorem value_zero {c : ℕ → E} {k : ℕ} {a : ℂ} (h : ∀ u, u ≠ a → value c k u = 0) (u : ℂ) :
    value c k u = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  let p : Polynomial ℂ := ∑ n ∈ range (k+1), Polynomial.C (f (c n)) * Polynomial.X^n
  have hp (u : ℂ) : p.eval u = f (value c k u) := by
    simp only [p,value,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,map_sum,map_smul,smul_eq_mul,mul_comm]
  have hz : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ((Set.finite_singleton a).infinite_compl.mono ?_)
    intro u hu
    change p.eval u = 0
    rw [hp,h u hu,map_zero]
  rw [← hp,hz,Polynomial.eval_zero]

/-- Division by a linear factor. -/
theorem divide (k : ℕ) : ∀ (c : ℕ → E) (a : ℂ), value c (k+1) a = 0 →
    ∃ b : ℕ → E, b k = c (k+1) ∧ ∀ u, value c (k+1) u = (u-a) • value b k u := by
  induction k with
  | zero =>
    intro c a h
    refine ⟨fun _ => c 1,rfl,fun u => ?_⟩
    simp only [value,zero_add,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,one_smul] at h ⊢
    rw [sub_smul,eq_neg_of_add_eq_zero_left h]
    abel
  | succ k ih =>
    intro c a h
    let e : ℕ → E := fun n => if n = k+1 then c (k+1) + a • c (k+2) else c n
    have he (u : ℂ) : value c (k+2) u = value e (k+1) u + ((u-a)*u^(k+1)) • c (k+2) := by
      have hc : value e k u = value c k u := Finset.sum_congr rfl fun n hn => by
        rw [mem_range] at hn
        simp only [e,ite_eq_right (show n ≠ k+1 by omega)]
      rw [value_succ c (k+1),value_succ c k,value_succ e k,hc]
      simp only [e,ite_true,smul_add,smul_smul,sub_mul,sub_smul]
      rw [show a*u^(k+1) = u^(k+1)*a by ring,show u*u^(k+1) = u^(k+1+1) by ring]
      abel
    obtain ⟨b,hb,hv⟩ := ih e a (by simpa [he] using h)
    refine ⟨fun n => if n = k+1 then c (k+2) else b n,ite_eq_left rfl,fun u => ?_⟩
    have hc : value (fun n => if n = k+1 then c (k+2) else b n) k u = value b k u :=
      Finset.sum_congr rfl fun n hn => by
        rw [mem_range] at hn
        simp only [ite_eq_right (show n ≠ k+1 by omega)]
    rw [he,hv,value_succ _ k,hc]
    simp only [ite_true,smul_add,smul_smul]

/-- Polynomial solutions of degree k with a given leading coefficient. -/
structure Solves (A B : E →ₗ[ℂ] F) (x : E) (k : ℕ) (c : ℕ → E) : Prop where
  leading : c k = x
  equation : ∀ u, u • A (value c k u) + B (value c k u) = 0

variable {A B : E →ₗ[ℂ] F} {x : E}

private theorem equation_value (A B : E →ₗ[ℂ] F) (c : ℕ → E) (k : ℕ) (u : ℂ) :
    u • A (value c k u) + B (value c k u) =
      value (fun n => (if n = 0 then 0 else A (c (n-1))) + if n ≤ k then B (c n) else 0) (k+1) u := by
  have h₁ : u • A (value c k u) =
      ∑ n ∈ range (k+2), u^n • (if n = 0 then 0 else A (c (n-1))) := by
    rw [Finset.sum_range_succ']
    simp only [value,map_sum,map_smul,Finset.smul_sum,smul_smul,pow_succ',Nat.add_eq_zero_iff,
      one_ne_zero,and_false,ite_false,Nat.add_sub_cancel,ite_true,smul_zero,add_zero]
  have h₂ : B (value c k u) = ∑ n ∈ range (k+2), u^n • (if n ≤ k then B (c n) else 0) := by
    rw [Finset.sum_range_succ,ite_eq_right (by omega),smul_zero,add_zero,value,map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    rw [map_smul,ite_eq_left (by omega)]
  rw [h₁,h₂,← Finset.sum_add_distrib]
  simp only [← smul_add]
  rfl

/-- A formal solution has a polynomial multiple. -/
theorem terminates [FiniteDimensional ℂ F] {M : ℕ → E} (h₀ : A (M 0) = 0)
    (h : ∀ n, A (M (n+1)) + B (M n) = 0) : ∃ k c, Solves A B (M 0) k c := by
  let K := Module.finrank ℂ F
  let G : (Fin (K+1) → ℂ) →ₗ[ℂ] F := ∑ i : Fin (K+1), (LinearMap.proj i).smulRight (B (M (K-i)))
  have hg (f) : G f = ∑ i : Fin (K+1), f i • B (M (K-i)) := by simp [G,LinearMap.sum_apply]
  obtain ⟨f,hf,hf₀⟩ : ∃ f, G f = 0 ∧ f ≠ 0 := by
    have hn : LinearMap.ker G ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [K])
    obtain ⟨f,hf,h⟩ := (Submodule.ne_bot_iff _).mp hn
    exact ⟨f,hf,h⟩
  let g : ℕ → ℂ := fun i => if hi : i < K+1 then f ⟨i,hi⟩ else 0
  have hg' : ∑ i ∈ range (K+1), g i • B (M (K-i)) = 0 := by
    rw [← hf,hg,Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show g i = f i from dite_eq_left i.2]
  have he : ∃ i, g i ≠ 0 := by
    by_contra hc
    exact hf₀ (funext fun i => not_not.mp fun h => hc ⟨i,by rwa [show g i = f i from dite_eq_left i.2]⟩)
  classical
  let m := Nat.find he
  have hm : g m ≠ 0 := Nat.find_spec he
  have hl (i) (hi : i < m) : g i = 0 := not_not.mp (Nat.find_min he hi)
  have hmK : m ≤ K := by
    by_contra hc
    exact hm (by simp only [g,dite_eq_right (show ¬ m < K+1 by omega)])
  let y : ℕ → E := fun n => ∑ i ∈ range (n+1), g i • M (n-i)
  have hy₀ : y m = g m • M 0 := by
    simp only [y]
    rw [Finset.sum_range_succ,Finset.sum_eq_zero,zero_add,Nat.sub_self]
    intro i hi
    rw [hl i (mem_range.mp hi),zero_smul]
  have hy₁ (n) : A (y (n+1)) + B (y n) = 0 := by
    simp only [y]
    rw [Finset.sum_range_succ,map_add,map_sum,map_sum,Nat.sub_self,map_smul,h₀,smul_zero,add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [map_smul,map_smul,← smul_add,show n+1-i = n-i+1 by omega,h,smul_zero]
  have hy₂ : B (y K) = 0 := by
    simp only [y,map_sum,map_smul]
    exact hg'
  refine ⟨K-m,fun n => (g m)⁻¹ • y (K-n),?_,fun u => ?_⟩
  · simp only [show K-(K-m) = m by omega,hy₀,smul_smul,inv_mul_cancel₀ hm,one_smul]
  · rw [equation_value,value]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [mem_range] at hn
    refine smul_eq_zero_of_right _ ?_
    by_cases h₁ : n = 0
    · simp only [h₁,ite_true,Nat.zero_le,Nat.sub_zero,map_smul,hy₂,smul_zero,add_zero]
    · by_cases h₂ : n ≤ K-m
      · have hs := hy₁ (K-n)
        rw [show K-n+1 = K-(n-1) by omega] at hs
        simp only [ite_eq_right h₁,ite_eq_left h₂,map_smul,← smul_add,hs,smul_zero]
      · have hs : y (K-(n-1)) = g m • M 0 := by rw [show K-(n-1) = m by omega,hy₀]
        simp only [ite_eq_right h₁,ite_eq_right h₂,map_smul,hs,h₀,smul_zero,add_zero]

/-- There is a polynomial solution without a common zero. -/
theorem primitive [FiniteDimensional ℂ F] {M : ℕ → E} (h₁ : M 0 ≠ 0) (h₀ : A (M 0) = 0)
    (h : ∀ n, A (M (n+1)) + B (M n) = 0) :
    ∃ k c, Solves A B (M 0) k c ∧ ∀ u, value c k u ≠ 0 := by
  classical
  have he : ∃ k, ∃ c, Solves A B (M 0) k c := terminates h₀ h
  obtain ⟨c,hc⟩ := Nat.find_spec he
  refine ⟨Nat.find he,c,hc,fun a ha => ?_⟩
  rcases hk : Nat.find he with _ | k
  · rw [hk] at ha hc
    simp only [value,zero_add,Finset.sum_range_one,pow_zero,one_smul] at ha
    exact h₁ (hc.leading ▸ ha)
  · rw [hk] at ha hc
    obtain ⟨b,hb,hv⟩ := divide k c a ha
    refine Nat.find_min he (show k < Nat.find he by omega) ⟨b,hb.trans hc.leading,fun u => ?_⟩
    rw [equation_value]
    refine value_zero (a:=a) (fun u hu => ?_) u
    rw [← equation_value]
    have := hc.equation u
    rw [hv,map_smul,map_smul,smul_comm u,← smul_add] at this
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hu)

/-- A monic polynomial of positive degree with operator coefficients is singular at some point. -/
theorem singular [FiniteDimensional ℂ E] [Nontrivial E] {c : ℕ → Module.End ℂ E} {k : ℕ}
    (hc : c (k+1) = 1) : ∃ u, ∃ x : E, x ≠ 0 ∧ value c (k+1) u x = 0 := by
  let C : Module.End ℂ (Fin (k+1) → E) := LinearMap.pi fun i =>
    if hi : (i:ℕ)+1 < k+1 then LinearMap.proj ⟨i+1,hi⟩ else -∑ n : Fin (k+1), (c n) ∘ₗ LinearMap.proj n
  obtain ⟨u,hu⟩ := Module.End.exists_eigenvalue C
  obtain ⟨y,hy,hy₀⟩ := hu.exists_hasEigenvector
  have hh := Module.End.mem_eigenspace_iff.mp hy
  have hs (i : ℕ) (hi : i+1 < k+1) : y ⟨i+1,hi⟩ = u • y ⟨i,by omega⟩ := by
    have := congrFun hh ⟨i,by omega⟩
    simp only [C,LinearMap.pi_apply,dite_eq_left hi,LinearMap.proj_apply,Pi.smul_apply] at this
    exact this
  have hp (i : ℕ) (hi : i < k+1) : y ⟨i,hi⟩ = u^i • y 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [hs i hi,ih (by omega),smul_smul,pow_succ']
  refine ⟨u,y 0,fun h => hy₀ (funext fun i => by simpa [h] using hp i i.2),?_⟩
  have hl := congrFun hh ⟨k,by omega⟩
  simp only [C,LinearMap.pi_apply,lt_irrefl,dite_false,LinearMap.neg_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,Pi.smul_apply] at hl
  rw [value_succ,hc,LinearMap.add_apply,value,LinearMap.sum_apply,Finset.sum_range]
  have hq : ∑ n : Fin (k+1), (u^(n:ℕ) • c n) (y 0) = ∑ n : Fin (k+1), c n (y n) :=
    Finset.sum_congr rfl fun n _ => by rw [hp n n.2,map_smul,LinearMap.smul_apply]
  rw [hq,neg_eq_iff_eq_neg.mp hl,hp k (by omega)]
  simp [smul_smul,pow_succ']

end Kpz.Yangian.Corrected.Pencil
