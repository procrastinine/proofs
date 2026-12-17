import Kpz.Yangian.SupportedLine

/-!
# Different supported nodes cannot contribute to a commuting site

Suppose a minimal root of degree two uses one copy of a given
supported node. Its two degree-one factors then use distinct nodes.
Pairing the ordered splitting relation with the lowering operators
in reverse order forces a positive scalar. Raising by the original
root shows that the same scalar is nonpositive.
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

lemma degree_pos_pairing (D : SimpleRoots R K) (ha : 0 < D.degree f a) :
    0 < D.pairing f a := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show
    ∑ i, (if 0 < f i then D.m i a else 0) ≠ 0 from ha.ne')
  split at hi
  next h => exact pairing_pos h (Nat.pos_of_ne_zero hi)
  contradiction

lemma pairing_nonneg (D : SimpleRoots R K) (f : K → ℕ) (a : J) :
    0 ≤ D.pairing f a := by
  by_cases h : D.degree f a = 0
  · rw [D.zero_pairing h]
  exact (D.degree_pos_pairing (Nat.pos_of_ne_zero h)).le

lemma independent_nodes (D : SimpleRoots R K) (hi : 0 < f i)
    (ha : D.degree f a = 1) (hb : D.degree f b = 1)
    (hma : D.m i a ≠ 0) (hmb : D.m i b = 0) :
    R.E b * R.F a = R.F a * R.E b := by
  have h₁ (k : J) : R.N a k b = 0 := by
    by_contra hn
    have := D.sum _ _ _ hn i
    omega
  have h₂ (k : J) : R.N b k a = 0 := by
    by_contra hn
    have := D.sum _ _ _ hn i
    have := D.degree_add f hn
    have := D.le_degree hi k
    omega
  symm
  apply sub_eq_zero.mp
  have hne : a ≠ b := fun e => hma ((congrArg (D.m i) e).trans hmb)
  rw [← ad_apply,RootBrackets.F,R.mixed a b hne]
  simp only [h₁,h₂,Complex.ofReal_zero,zero_smul,add_zero,Finset.sum_const_zero]

namespace MinimalPair

variable (m : D.MinimalPair f γ) (H : D.HighestWeight f v) (fr : RootFrame R ρ)

include H fr in
lemma project_high (h : R.N a b γ ≠ 0) (h₁ : D.degree f a = 1)
    (h₂ : D.degree f b = 1) :
    R.E a * (R.E b * (R.F γ * v)) =
      ((R.N a b γ:ℂ) * (D.pairing f a:ℂ)) • v := by
  classical
  have hγ : D.degree f γ = 2 := by rw [D.degree_add f h,h₁,h₂]
  rw [H.highest.offDiagonal (show b ≠ γ by intro e; rw [e,hγ] at h₂; omega),
    mul_neg,Finset.mul_sum,Finset.sum_eq_single a]
  · rw [mul_smul_comm,H.raise_same fr,smul_smul,R.anti b a,Complex.ofReal_neg,neg_mul,neg_smul,neg_neg]
  · intro k _ hk
    by_cases he : R.N b k γ = 0
    · rw [he,Complex.ofReal_zero,zero_smul,mul_zero]
    have := D.degree_add f he
    rw [mul_smul_comm,H.raise_other fr (Ne.symm hk) (by omega),smul_zero]
  exact fun h => (h (mem_univ a)).elim

include m H fr in
lemma project_split (hi : 0 < f i) (h : R.N a b γ ≠ 0)
    (hma : D.m i a = 1) (hmb : D.m i b = 0) :
    R.E a * (R.E b * (∑ j, ∑ k, ((D.m i j:ℂ) * R.N j k γ) •
      (R.F j * (R.F k * v)))) =
      ((R.N a b γ:ℂ) * (D.pairing f b:ℂ) * D.pairing f a) • v := by
  classical
  obtain ⟨ha,hb⟩ := m.split a b h
  have hw (j k : J) (hj : D.m i j ≠ 0) (he : R.N j k γ ≠ 0) :
      R.E b * (R.F j * (R.F k * v)) = R.F j * (R.E b * (R.F k * v)) := by
    rw [← mul_assoc,D.independent_nodes hi (m.split _ _ he).1 hb hj hmb,mul_assoc]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_eq_single a]
  · rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_eq_single b]
    · rw [mul_smul_comm,hw a b (by omega) h,H.raise_same fr,mul_smul_comm,
        mul_smul_comm,mul_smul_comm,H.raise_same fr,hma,Nat.cast_one,one_mul,
        smul_smul,smul_smul,mul_assoc]
    · intro k _ hk
      by_cases he : R.N a k γ = 0
      · rw [he,Complex.ofReal_zero,mul_zero,zero_smul,mul_zero,mul_zero]
      rw [mul_smul_comm,hw a k (by omega) he,H.raise_other fr (Ne.symm hk)
        ((m.split a k he).2.trans_le hb.ge),mul_zero,smul_zero,mul_zero]
    exact fun h => (h (mem_univ b)).elim
  · intro j _ hj
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases he : R.N j k γ = 0
    · rw [he,Complex.ofReal_zero,mul_zero,zero_smul,mul_zero,mul_zero]
    by_cases hz : D.m i j = 0
    · rw [hz,Nat.cast_zero,zero_mul,zero_smul,mul_zero,mul_zero]
    rw [mul_smul_comm,hw j k hz he]
    by_cases hk : b = k
    · subst k
      rw [H.raise_same fr,mul_smul_comm,mul_smul_comm,mul_smul_comm,
        H.raise_other fr (Ne.symm hj) ((m.split _ _ he).1.trans_le ha.ge),smul_zero,smul_zero]
    rw [H.raise_other fr hk ((m.split _ _ he).2.trans_le hb.ge),mul_zero,smul_zero,mul_zero]
  exact fun h => (h (mem_univ a)).elim

include m H fr in
lemma scalar_nonpositive (i : K) (z : ℂ)
    (hz : (∑ a, ∑ b, ((D.m i a:ℂ) * R.N a b γ) •
      (R.F a * (R.F b * v))) = z • (R.F γ * v)) : z.re ≤ 0 := by
  let q (a b : J) : ℝ := -(D.m i a:ℝ) * (R.N a b γ)^2 * D.pairing f b
  have h (a b : J) : R.E γ * (((D.m i a:ℂ) * R.N a b γ) •
      (R.F a * (R.F b * v))) = (q a b : ℂ) • v := by
    by_cases he : R.N a b γ = 0
    · simp [he,q]
    obtain ⟨ha,hb⟩ := m.split a b he
    rw [mul_smul_comm,H.raise_two fr ha hb m.two.ge,smul_smul]
    congr 1
    unfold q
    push_cast
    ring
  have he := congrArg (fun X => R.E γ * X) hz
  simp only [Finset.mul_sum,h,← Finset.sum_smul,← Complex.ofReal_sum] at he
  rw [mul_smul_comm,H.raise_same fr,smul_smul] at he
  have hs := congrArg Complex.re (smul_left_injective ℂ H.nonzero he)
  rw [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] at hs
  have hp : 0 < D.pairing f γ := D.degree_pos_pairing (by rw [m.two]; omega)
  apply nonpos_of_mul_nonpos_left _ hp
  rw [← hs]
  refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => ?_
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _))
    (D.pairing_nonneg f _)

include m H fr in
theorem exclude_simple (hc : R.Commuting) (hi : 0 < f i) (hmi : D.m i γ = 1) : False := by
  have : Nonempty J := ⟨γ⟩
  obtain ⟨j,b,hb⟩ := m.has_split fr.positive
  obtain ⟨a,b,he,hma,hmb⟩ : ∃ a b, R.N a b γ ≠ 0 ∧ D.m i a = 1 ∧ D.m i b = 0 := by
    have hs := D.sum _ _ _ hb i
    by_cases ha : D.m i (D.α j) = 1
    · exact ⟨_,_,hb,ha,by omega⟩
    exact ⟨_,_,anti_ne R hb,by omega,by omega⟩
  obtain ⟨w,hw⟩ := D.values_node fr i
  obtain ⟨z,hz⟩ := m.linear_relation H fr hc w
  simp only [hw,Complex.ofReal_natCast] at hz
  have hle := m.scalar_nonpositive H fr i z hz
  have hu := m.project_split H fr hi he hma hmb
  obtain ⟨ha,hb⟩ := m.split _ _ he
  rw [hz,mul_smul_comm,mul_smul_comm,project_high H fr he ha hb,smul_smul] at hu
  have he' := smul_left_injective ℂ H.nonzero hu
  have pa := D.degree_pos_pairing (f:=f) (a:=a) (by omega)
  have pb := D.degree_pos_pairing (f:=f) (a:=b) (by omega)
  have hn := Complex.ofReal_ne_zero.mpr pa.ne'
  have hn' := Complex.ofReal_ne_zero.mpr he
  have hz' : z = (D.pairing f b:ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero hn' hn)
    rw [he']
    ring
  rw [hz',Complex.ofReal_re] at hle
  exact pb.not_ge hle

end MinimalPair

/-- Distinct nonzero Dynkin labels are impossible for a passing site. -/
theorem HighestWeight.unique_supported (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (hc : R.Commuting) (hi : 0 < f i) (hj : 0 < f j) : i = j := by
  have : Nonempty J := ⟨D.θ⟩
  by_contra h
  obtain ⟨x,hx,hd⟩ := D.distinct_pair fr.positive hi hj h
  obtain ⟨γ,m,hm⟩ := D.minimal_pair fr.positive hd
  obtain ⟨k,b,hb⟩ := m.has_split fr.positive
  obtain ⟨l,hl,ha,_⟩ := D.degree_one (m.split _ _ hb).1
  apply m.exclude_simple H fr hc hl
  have := hm l
  rw [hx] at this
  rw [D.sum _ _ _ hb l] at this ⊢
  omega

theorem HighestWeight.single_label [DecidableEq K] (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (hc : R.Commuting) :
    ∃ i, 0 < f i ∧ f = Pi.single i (f i) := by
  have : Nonempty J := ⟨D.θ⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (H.nontrivial fr.positive.ne')
  have hp := Nat.pos_of_ne_zero hi
  refine ⟨i,hp,?_⟩
  funext j
  by_cases he : j = i
  · rw [he,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne he]
  exact Classical.byContradiction (fun hj => he (H.unique_supported fr hc (Nat.pos_of_ne_zero hj) hp))

end Kpz.Yangian.SimpleRoots

