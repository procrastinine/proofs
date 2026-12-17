import Kpz.Yangian.Physical

/-!
# Consistent scattering phases on coordinate graphs

Suppose the split Casimir eigenvalue is a sum of functions of
integer coordinates and each edge changes one coordinate by one.
Products of the elementary phase factors then solve the graph
equations even when the graph contains cycles. Their additive
counterpart gives the interaction eigenvalues directly.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The forward step from y to x changes coordinate i only. -/
def UnitStep (x y : I → ℕ) (i : I) : Prop :=
  x i = y i + 1 ∧ ∀ k, k ≠ i → x k = y k

/-- A separable coordinate description of the vertices. -/
structure Coordinates (J I : Type*) where
  pos : J → I → ℕ
  axis : I → ℕ → ℝ
  base : ℝ
  gap : ∀ j i, ∀ n < pos j i, axis i (n+1) ≠ axis i n

namespace Coordinates

variable (C : Coordinates J I)

def value (j : J) := C.base + ∑ i, C.axis i (C.pos j i)

def diff (i : I) (n : ℕ) := C.axis i (n+1) - C.axis i n

def raw (u : ℝ) (j : J) : ℂ :=
  ∏ i, ∏ n ∈ Finset.range (C.pos j i), phase (C.diff i n) u

def labels (r : J) (u : ℝ) (j : J) : ℂ := C.raw u j / C.raw u r

def energy (j : J) : ℝ :=
  ∑ i, ∑ n ∈ Finset.range (C.pos j i), 4 / C.diff i n

variable {C} {j k : J} {i : I}

omit [Fintype J] in
lemma value_step (hs : UnitStep (C.pos j) (C.pos k) i) :
    C.value j - C.value k = C.diff i (C.pos k i) := by
  rw [value,value,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    Finset.sum_eq_single i,hs.1,diff]
  · intro a _ ha
    rw [hs.2 a ha,sub_self]
  · simp

omit [Fintype I] [Fintype J] in
lemma diff_ne (hs : UnitStep (C.pos j) (C.pos k) i) :
    C.diff i (C.pos k i) ≠ 0 :=
  sub_ne_zero.mpr (C.gap j i _ (by rw [hs.1]; exact Nat.lt_succ_self _))

omit [Fintype J] in
lemma raw_ne (C : Coordinates J I) (u : ℝ) (j : J) : C.raw u j ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun n hn => ?_
  exact phase_ne_zero (sub_ne_zero.mpr (C.gap j i n (Finset.mem_range.mp hn))) u

omit [Fintype J] in
lemma raw_step (hs : UnitStep (C.pos j) (C.pos k) i) (u : ℝ) :
    C.raw u j = phase (C.diff i (C.pos k i)) u * C.raw u k := by
  classical
  let p := fun a : I => if a = i then phase (C.diff i (C.pos k i)) u else 1
  have hp : ∏ a, p a = phase (C.diff i (C.pos k i)) u := by simp [p]
  rw [← hp,raw,raw,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a = i
  · subst a
    simp [p,hs.1,Finset.prod_range_succ,mul_comm]
  simp [p,ha,hs.2 a ha]

omit [Fintype J] in
lemma energy_step (hs : UnitStep (C.pos j) (C.pos k) i) :
    C.energy j - C.energy k = 4 / C.diff i (C.pos k i) := by
  rw [energy,energy,← Finset.sum_sub_distrib,Finset.sum_eq_single i,hs.1,Finset.sum_range_succ,
    add_sub_cancel_left]
  · intro a _ ha
    rw [hs.2 a ha,sub_self]
  · simp

variable {N : ℕ} {G : LieAlg N} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Rep G ι} {B : Rep G κ} {S : PairSpectrum A B J}

structure Matches (C : Coordinates J I) (S : PairSpectrum A B J) : Prop where
  spectral : ∀ j, S.x j = C.value j
  step : ∀ ⦃j k⦄, S.graph.Adj j k →
    ∃ i, UnitStep (C.pos j) (C.pos k) i ∨ UnitStep (C.pos k) (C.pos j) i

namespace Matches

variable (h : C.Matches S)

include h

lemma forward (hs : UnitStep (C.pos j) (C.pos k) i) :
    S.x j - S.x k = C.diff i (C.pos k i) := by
  rw [h.spectral,h.spectral,value_step hs]

lemma gaps : S.Gaps := by
  intro j k he
  obtain ⟨i,hi | hi⟩ := h.step he
  · exact sub_ne_zero.mp ((h.forward hi).symm ▸ diff_ne hi)
  exact Ne.symm (sub_ne_zero.mp ((h.forward hi).symm ▸ diff_ne hi))

lemma energy (he : S.graph.Adj j k) :
    C.energy j - C.energy k = 4 / (S.x j - S.x k) := by
  obtain ⟨i,hi | hi⟩ := h.step he
  · rw [h.forward hi,energy_step hi]
  rw [← neg_sub,energy_step hi,← neg_sub (S.x k),h.forward hi,div_neg]

theorem phases (r : J) : S.Labels r (C.labels r) := by
  refine ⟨h.gaps,fun u => div_self (C.raw_ne u r),fun u => (S.ratio_iff_phase h.gaps).mpr ?_⟩
  intro j k he
  rw [labels,labels,← mul_div_assoc]
  congr 1
  obtain ⟨i,hi | hi⟩ := h.step he
  · rw [h.forward hi,raw_step hi]
  rw [← neg_sub (S.x k),h.forward hi,phase_flip,raw_step hi,
    inv_mul_cancel_left₀ (phase_ne_zero (diff_ne hi) u)]

end Matches

variable {d : ℕ} {V : Rep G (Fin d)} {T : TensorSquare V J}

theorem rule (h : C.Matches T.pair) : T.Rule C.energy 8 := by
  intro j k he
  have hn := (T.gaps_iff.mp h.gaps) he
  have hp := h.energy (j := j) (k := k) (by rw [T.pair_graph]; exact he)
  rw [T.pair_gap] at hp
  refine ⟨hn,?_⟩
  rw [hp,div_div_eq_mul_div]
  ring

end Coordinates

end Kpz.Yangian
