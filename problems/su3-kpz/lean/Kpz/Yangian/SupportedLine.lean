import Kpz.Yangian.SupportedActions

/-!
# The eigenline at a minimal root of degree two

On the vectors of interest every other raiser of degree two or
more vanishes. Subtracting the unweighted lowering-raising sum
therefore gives the same positive-kernel argument as at a highest
root, now on a slice selected by the supported labels.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

namespace MinimalPair

variable (m : D.MinimalPair f γ)

include m in
lemma degree_zero (H : D.HighestWeight f v) (ha : D.degree f a = 0) :
    R.E a * (R.F γ * v) = 0 := by
  have hne : a ≠ γ := fun e => by rw [e,m.two] at ha; omega
  rw [H.highest.offDiagonal hne,neg_eq_zero]
  refine Finset.sum_eq_zero fun b _ => ?_
  have he : R.N a b γ = 0 := by
    by_contra hn
    have := (m.split _ _ hn).1
    omega
  rw [he,Complex.ofReal_zero,zero_smul]

include m in
lemma zero_grade (H : D.HighestWeight f v) :
    R.zeroGrade (fun i => D.degree f i) * (R.F γ * v) = 0 := by
  rw [RootBasis.zeroGrade,Finset.sum_mul]
  refine Finset.sum_eq_zero fun a _ => ?_
  split
  · next h =>
      rw [RootBrackets.block,mul_assoc,m.degree_zero H (Nat.cast_eq_zero.mp h),mul_zero]
  exact zero_mul _

include m in
lemma high (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (hc : 2 ≤ D.degree f c) (hne : c ≠ γ) : R.E c * (R.F γ * v) = 0 :=
  H.raise_other fr hne (m.two.trans_le hc)

include m in
lemma high_weighted (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (hc : 2 ≤ D.degree f c) (hne : c ≠ γ) (u : J → ℝ) :
    R.E c * (R.K u * (R.F γ * v)) = 0 := by
  rw [H.highest.splitting (H.raise_same fr γ),mul_sub,mul_smul_comm,
    m.high H fr hc hne,smul_zero,zero_sub,neg_eq_zero,Finset.mul_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases he : R.N a b γ = 0
  · rw [he,Complex.ofReal_zero,mul_zero,zero_smul,mul_zero]
  have hz : R.N a b c = 0 := by
    by_contra hn
    exact hne (D.distinct ((RootBasis.weight_add hn).trans (RootBasis.weight_add he).symm))
  obtain ⟨ha,hb⟩ := m.split _ _ he
  rw [mul_smul_comm,H.raise_two fr ha hb hc,hz,Complex.ofReal_zero,zero_mul,
    neg_zero,zero_smul,smul_zero]

include m in
lemma scalar (H : D.HighestWeight f v) (fr : RootFrame R ρ) (u : J → ℝ) :
    R.E γ * (R.K u * (R.F γ * v)) ∈ ℂ ∙ v := by
  rw [H.highest.splitting (H.raise_same fr γ),mul_sub,mul_smul_comm,H.raise_same fr γ]
  apply Submodule.sub_mem
  · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  by_cases he : R.N a b γ = 0
  · rw [he,Complex.ofReal_zero,mul_zero,zero_smul,mul_zero]
    exact Submodule.zero_mem _
  obtain ⟨ha,hb⟩ := m.split _ _ he
  rw [mul_smul_comm,H.raise_two fr ha hb m.two.ge]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

include m in
lemma difference {X : One d} (hx : ∀ i, 2 ≤ D.degree f i → i ≠ γ → R.E i * X = 0) :
    (R.K (fun i => D.degree f i) - ∑ i, R.block i) * X =
      (R.block γ - R.zeroGrade (fun i => D.degree f i)) * X := by
  classical
  have he : R.block γ * X = ∑ i, if i = γ then R.block i * X else 0 := by simp
  rw [RootBrackets.K,RootBrackets.weighted,sub_mul,sub_mul,he,RootBasis.zeroGrade,
    Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a = γ
  · subst a
    norm_num [m.two,two_smul,add_mul]
  by_cases h0 : D.degree f a = 0
  · simp [h,h0]
  by_cases h1 : D.degree f a = 1
  · simp [h,h1]
  simp [h,h0,RootBrackets.block,mul_assoc,hx a (by omega) h]

include m in
theorem line (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (hc : R.Commuting) (u : I → ℝ) :
    R.K (R.values u) * (R.F γ * v) ∈ ℂ ∙ (R.F γ * v) := by
  by_cases hu : R.F γ * v = 0
  · simp [hu]
  have : Nonempty J := ⟨γ⟩
  obtain ⟨w,hw⟩ := D.degree_values fr f
  have hw' : R.values w = fun j => (D.degree f j:ℝ) := funext hw
  let g : J → ℝ := fun j => (D.degree f j:ℝ)
  let L := R.K (R.values u)
  let A := R.K g - ∑ i, R.block i
  let U := R.F γ * v
  let W := L * U
  have ha : A * L = L * A := by
    unfold A g L
    rw [sub_mul,mul_sub,← hw',hc w u,R.commute_sum fr.positive.ne' (fun a => R.preserves a _)]
  obtain ⟨c,hp,he⟩ := H.highest.positive fr.positive.ne' hu
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (m.scalar H fr (R.values u))
  have h₀ : R.zeroGrade g * U = 0 := m.zero_grade H
  have hU : A * U = c • U := by
    rw [show A * U = (R.block γ - R.zeroGrade g) * U from
      m.difference (fun _ ht hn => m.high H fr ht hn),sub_mul,h₀,sub_zero,
      RootBrackets.block,mul_assoc]
    unfold U
    rw [he,mul_smul_comm]
  have hW : (R.block γ - R.zeroGrade g) * W = c • W := by
    rw [show (R.block γ - R.zeroGrade g) * W = A * W from
      (m.difference (fun _ ht hn => m.high_weighted H fr ht hn _)).symm]
    unfold W
    rw [← mul_assoc,ha,mul_assoc,hU,mul_smul_comm]
  have hz' : R.block γ * W = z • U := by
    rw [RootBrackets.block,mul_assoc]
    unfold W U L
    rw [← hz,mul_smul_comm]
  rw [sub_mul,hz'] at hW
  have hh : R.zeroGrade g * W = 0 := by
    apply R.zeroGrade_kernel g hp
    conv_lhs => rw [show R.zeroGrade g * W = z • U - c • W by rw [← hW]; abel]
    rw [mul_sub,mul_smul_comm,mul_smul_comm,h₀,smul_zero,zero_sub]
  rw [hh,sub_zero] at hW
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c⁻¹ * z,?_⟩
  change (c⁻¹ * z) • U = W
  rw [← smul_smul,hW,inv_smul_smul₀]
  exact fun e => hp.ne' (by rw [e]; rfl)

include m in
theorem linear_relation (H : D.HighestWeight f v) (fr : RootFrame R ρ)
    (hc : R.Commuting) (u : I → ℝ) :
    ∃ z : ℂ, (∑ a, ∑ b, ((R.values u a:ℂ) * R.N a b γ) •
      (R.F a * (R.F b * v))) = z • (R.F γ * v) := by
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (m.line H fr hc u)
  rw [H.highest.splitting (H.raise_same fr γ)] at hz
  refine ⟨(R.values u γ:ℂ) * (D.pairing f γ:ℂ) - z,?_⟩
  rw [sub_smul,hz]
  abel

end MinimalPair

end Kpz.Yangian.SimpleRoots

