module

public import Squeezing.HomogeneousTriangle

@[expose] public section

/-!
# A finite waiting time for a simultaneous phase target

A gap is imposed only on integer combinations whose target is nonzero.
Small frequencies with zero target offset are harmless by positivity
of the triangular average. The bound applies to any finite real lists.
-/

noncomputable section
namespace Squeezing.Homogeneous

open Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {M : ℕ} {E F : ι → ℝ} {T δ ε : ℝ}

def Gap (M : ℕ) (E F : ι → ℝ) (δ : ℝ) :=
  ∀ n : ι → ℤ, (∀ i, |n i| ≤ (M:ℤ)) → dot n F ≠ 0 → δ ≤ |dot n E|

def PhaseGap (M : ℕ) (E F : ι → ℝ) (δ : ℝ) :=
  ∀ n : ι → ℤ, (∀ i, |n i| ≤ (M:ℤ)) → phase (dot n F) ≠ 1 → δ ≤ |dot n E|

theorem Gap.phase_gap (h : Gap M E F δ) : PhaseGap M E F δ :=
  fun n hn hx => h n hn (fun he => hx (he ▸ phase_zero))

def displacement (E F : ι → ℝ) (t : ℝ) (i : ι) := t*E i-F i

theorem dot_displacement (n : ι → ℤ) (E F : ι → ℝ) (t : ℝ) :
    dot n (displacement E F t) = t*dot n E-dot n F := by
  rw [dot,dot,dot,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold displacement
  ring

theorem test_continuous (M : ℕ) (E F : ι → ℝ) (T : ℝ) :
    Continuous (fun u => test M (displacement E F (u*T))) := by
  unfold test atom phase displacement
  fun_prop

theorem PhaseGap.term (h : PhaseGap M E F δ) (hd : 0 < δ) (ht : 0 < T)
    (hb : 2 ≤ T*δ) (k l : Label ι M) :
    -(4/(T*δ)) ≤ response (T*dot (diff k l) E) (dot (diff k l) F) := by
  by_cases hx : phase (dot (diff k l) F) = 1
  · have he (v : ℝ) : response v (dot (diff k l) F) = response v 0 := by
      unfold response
      congr 1
      funext u
      rw [←phase_re,phase_sub,hx,map_one,mul_one,phase_re,sub_zero]
    rw [he]
    exact le_trans (neg_nonpos.mpr (by positivity : 0 ≤ 4/(T*δ)))
      (response_nonneg _)
  have hn : T*δ ≤ |T*dot (diff k l) E| := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (h _ (diff_bound k l) hx) ht.le
  exact le_trans (neg_le_neg (div_le_div_of_nonneg_left (by norm_num) (by positivity) hn))
    (abs_le.mp (response_bound (hb.trans hn) _)).1

variable [DecidableEq ι]

theorem average_expansion (M : ℕ) (E F : ι → ℝ) (T : ℝ) :
    triangle (fun u => test M (displacement E F (u*T))) =
      ∑ k : Label ι M, ∑ l : Label ι M,
        weight k * weight l * response (T*dot (diff k l) E) (dot (diff k l) F) := by
  simp_rw [test_expansion,dot_displacement,mul_assoc]
  rw [triangle_sum _ (by intro i; fun_prop)]
  apply Finset.sum_congr rfl
  intro k _
  rw [triangle_sum _ (by intro i; fun_prop)]
  apply Finset.sum_congr rfl
  intro l _
  rw [triangle_mul,triangle_mul,response]

theorem PhaseGap.average (h : PhaseGap M E F δ) (hd : 0 < δ) (ht : 0 < T)
    (hb : 2 ≤ T*δ) :
    1/count ι M ≤ triangle (fun u => test M (displacement E F (u*T))) + 4/(T*δ) := by
  rw [average_expansion]
  let c := 4/(T*δ)
  let f (k l : Label ι M) := response (T*dot (diff k l) E) (dot (diff k l) F)
  have hl (k : Label ι M) : weight k^2 ≤
      ∑ l : Label ι M, weight k * weight l * (f k l + c) := by
    have hp (l : Label ι M) (_ : l ∈ Finset.univ) : 0 ≤ weight k * weight l * (f k l + c) :=
      mul_nonneg (mul_nonneg (weight_nonneg _) (weight_nonneg _))
        (by linarith only [show -c ≤ f k l from h.term hd ht hb k l])
    have hf : f k k = 1 := by simp [f,diff_dot,response_zero]
    refine le_trans ?_ (Finset.single_le_sum hp (Finset.mem_univ k))
    rw [hf,←sq]
    exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by unfold c; positivity))
  apply (diagonal M).trans
  apply (Finset.sum_le_sum (fun k _ => hl k)).trans_eq
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,total,
    one_mul,c,f]

omit [DecidableEq ι] in
/-- With M fixed by the requested accuracy, a gap δ on the relevant
frequencies guarantees an interior hit by time 8(M+1)^D / δ. -/
theorem quantitative_phase (h : PhaseGap M E F δ) (hd : 0 < δ) (hε : 0 < ε)
    (hM : (1-ε^2/4)^M < 1/(2*count ι M)) (hT : 8*count ι M ≤ T*δ) :
    ∃ t ∈ Set.Ioo 0 T, ∀ i, ‖phase (t*E i)-phase (F i)‖ < ε := by
  classical
  have hc := count_ge ι M
  have hp : 0 < count ι M := by linarith only [hc]
  have ht : 0 < T := pos_of_mul_pos_left (by linarith only [hT,hp] : 0 < T*δ) hd.le
  have hl := h.average hd ht (by linarith only [hT,hc])
  have he : 4/(T*δ) ≤ 1/(2*count ι M) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hT]
  have hu : 1/(2*count ι M) ≤ triangle (fun u => test M (displacement E F (u*T))) := by
    have hi : 1/count ι M = 2*(1/(2*count ι M)) := by field_simp
    linarith only [hi,hl,he]
  obtain ⟨u,hu',hv⟩ := triangle_hit (test_continuous M E F T) (hM.trans_le hu)
  refine ⟨u*T,⟨mul_pos hu'.1 ht,mul_lt_of_lt_one_left ht hu'.2⟩,?_⟩
  intro i
  rw [phase_distance]
  exact lt_of_not_ge fun hn => hv.not_ge (test_outside M _ hε.le i hn)

omit [DecidableEq ι] in
theorem quantitative (h : Gap M E F δ) (hd : 0 < δ) (hε : 0 < ε)
    (hM : (1-ε^2/4)^M < 1/(2*count ι M)) (hT : 8*count ι M ≤ T*δ) :
    ∃ t ∈ Set.Ioo 0 T, ∀ i, ‖phase (t*E i)-phase (F i)‖ < ε :=
  quantitative_phase h.phase_gap hd hε hM hT

end Squeezing.Homogeneous
