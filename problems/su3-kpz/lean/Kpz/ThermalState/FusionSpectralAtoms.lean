import Kpz.ThermalState.FusionPhases

/-!
# Laurent coefficients of the spectral trace
-/

noncomputable section

open Matrix Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.Operator Topology

namespace Kpz.ThermalState.Fusion

variable {J I : Type*} [Fintype J] [Fintype I]
variable {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
variable {N : ℕ} {G : LieAlg N} {A : Rep G α} {B : Rep G γ}


def spectralAtoms (P : PairSpectrum A B J) (C : Coordinates J I) : Atoms :=
  ∑ j, (-(rankWeight P j:ℂ)) •
    (∑ i, ∑ n ∈ Finset.range (C.pos j i), atom (gapIndex C i n))

variable {C : Coordinates J I} {z : ℂ}

lemma spectralAtoms_real (P : PairSpectrum A B J) (C : Coordinates J I) (k : ℤ) :
    (spectralAtoms P C k).im = 0 := by
  simp only [spectralAtoms,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
    Complex.im_sum,Complex.mul_im,Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,add_zero]
  simp [atom,Finsupp.single_apply,apply_ite Complex.im]

namespace Phases

omit [Fintype J] [Fintype I] in
lemma single (h : Phases C) (hz : RegularPoint z) (j : J) (i : I)
    (n : ℕ) (hn : n ∈ Finset.range (C.pos j i)) :
    rationalPhase (C.diff i n) z ≠ 0 ∧ AnalyticAt ℂ (rationalPhase (C.diff i n)) z := by
  obtain ⟨hk,he⟩ := h.gap j i n (Finset.mem_range.mp hn)
  rw [he]
  exact hz.phase hk

omit [Fintype J] [Fintype I] in
lemma single_log (h : Phases C) (hz : RegularPoint z) (j : J) (i : I)
    (n : ℕ) (hn : n ∈ Finset.range (C.pos j i)) :
    Complex.I * logDeriv (rationalPhase (C.diff i n)) z =
      - read z (atom (gapIndex C i n)) := by
  obtain ⟨hk,he⟩ := h.gap j i n (Finset.mem_range.mp hn)
  rw [he]
  exact hz.log hk

omit [Fintype J] [Fintype I] in
lemma axis (h : Phases C) (hz : RegularPoint z) (j : J) (i : I) :
    (∏ n ∈ Finset.range (C.pos j i), rationalPhase (C.diff i n) z) ≠ 0 ∧
    AnalyticAt ℂ (fun w => ∏ n ∈ Finset.range (C.pos j i), rationalPhase (C.diff i n) w) z :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun n hn => (h.single hz j i n hn).1),
    Finset.analyticAt_fun_prod _ (fun n hn => (h.single hz j i n hn).2)⟩

omit [Fintype J] in
lemma regular (h : Phases C) (hz : RegularPoint z) (j : J) :
    rawComplex C z j ≠ 0 ∧ AnalyticAt ℂ (fun w => rawComplex C w j) z :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (h.axis hz j i).1),
    Finset.analyticAt_fun_prod _ (fun i _ => (h.axis hz j i).2)⟩

omit [Fintype J] in
lemma log (h : Phases C) (hz : RegularPoint z) (j : J) :
    Complex.I * logDeriv (fun w => rawComplex C w j) z =
      -(∑ i, ∑ n ∈ Finset.range (C.pos j i), read z (atom (gapIndex C i n))) := by
  unfold rawComplex
  rw [logDeriv_fun_prod (s:=Finset.univ)
      (f:=fun i w => ∏ n ∈ Finset.range (C.pos j i), rationalPhase (C.diff i n) w)
      (fun i _ => (h.axis hz j i).1)
      (fun i _ => (h.axis hz j i).2.differentiableAt),Finset.mul_sum,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logDeriv_fun_prod (s:=Finset.range (C.pos j i))
      (f:=fun n => rationalPhase (C.diff i n)) (fun n hn => (h.single hz j i n hn).1)
      (fun n hn => (h.single hz j i n hn).2.differentiableAt),Finset.mul_sum,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (h.single_log hz j i)

variable (h : Phases C) (P : PairSpectrum A B J)
include h

lemma support : Supported (spectralAtoms P C) 2 := by
  intro k hk
  simp only [spectralAtoms,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun n hn => ?_
  exact Supported.atom (h.gap j i n (Finset.mem_range.mp hn)).1 _ hk

lemma unit (hz : RegularPoint z) : IsUnit (spectralGate P C z) :=
  (op_unit P (fun j => (h.regular hz j).1)).1

theorem trace (hz : RegularPoint z) :
    traceDerivative (spectralGate P C) z = read z (spectralAtoms P C) := by
  unfold spectralGate
  rw [traceDerivative_op P (fun j => (h.regular hz j).1)
    (fun j => (h.regular hz j).2.differentiableAt)]
  simp only [h.log hz,spectralAtoms,map_sum,map_smul,smul_eq_mul,neg_mul,mul_neg]

end Phases

end Kpz.ThermalState.Fusion
