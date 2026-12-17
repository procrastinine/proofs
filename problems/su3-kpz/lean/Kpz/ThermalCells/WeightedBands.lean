import Kpz.ThermalCells.CutDerivative

/-!
# A frequency band under spatial blocking

The microscopic Fourier sum is one scalar multiple of the last cut
current plus a time derivative. The scalar is bounded at every
momentum and bounded away from zero near momentum zero.
-/

noncomputable section

open Finset Filter Kpz.Setting
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H} {m : ℕ} [NeZero m]

variable {a : Fin m → H}

omit [NeZero m] in
theorem phase_bound (ha : ∀ i, a i ∈ E.core)
    (h : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ k w, E.band (a i) k w ≤ C*w^2)
    (s : Finset (Fin m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k r w,
      E.band (∑ i ∈ s, ph k i.val • a i) r w ≤ C*w^2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,fun k r w => ?_⟩
    have he := E.band_smul (E.core.zero_mem) 0 r w
    simpa only [sum_empty,zero_smul,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] using he.le
  | @insert i s hi ih =>
    obtain ⟨C,hc,hC⟩ := ih
    obtain ⟨D,hd,hD⟩ := h i
    refine ⟨2*(D+C),by positivity, fun k r w => ?_⟩
    rw [sum_insert hi]
    have hs : (∑ j ∈ s, ph k j.val • a j) ∈ E.core :=
      E.core.sum_mem fun j _ => E.core.smul_mem _ (ha j)
    refine (E.band_add (E.core.smul_mem (ph k i.val) (ha i)) hs r w).trans ?_
    rw [E.band_smul (ha i),norm_ph,one_pow,one_mul,mul_assoc 2,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hD r w) (hC k r w)) (by norm_num)

def phaseSum (m : ℕ) (k : ℝ) := ∑ i : Fin m, ph k i.val

lemma phaseSum_bound (m : ℕ) (k : ℝ) : ‖phaseSum m k‖ ≤ (m:ℝ) := by
  refine (norm_sum_le ..).trans_eq ?_
  simp only [norm_ph,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

lemma phaseSum_near (m : ℕ) [NeZero m] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℝ, |k| ≤ ε → (1/2:ℝ) ≤ ‖phaseSum m k‖ := by
  have hc : Continuous (phaseSum m) := by unfold phaseSum ph; fun_prop
  have h0 : (1/2:ℝ) < ‖phaseSum m 0‖ := by
    have he : phaseSum m 0 = (m:ℂ) := by simp [phaseSum,ph]
    rw [he,Complex.norm_natCast]
    have : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
    linarith
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp
    ((hc.norm.continuousAt (x:=0)).eventually (lt_mem_nhds h0))
  refine ⟨ε/2,by positivity,fun k hk => le_of_lt (he (y:=k) ?_)⟩
  rw [Real.dist_eq,sub_zero]; linarith

namespace Balance

variable (B : E.Balance m) (A : Charge E) (ha : A.q = ∑ i, B.q i)

omit [NeZero m] in
def cutSum (k : ℝ) := ∑ i, ph k i.val • B.cut i

omit [NeZero m] in
lemma cutSum_mem (k : ℝ) : B.cutSum k ∈ E.core :=
  E.core.sum_mem fun i _ => E.core.smul_mem _ (B.cut_mem i)

include ha in
omit [NeZero m] in
theorem cutSum_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k r w,
      E.band (B.cutSum k - phaseSum m k • A.j) r w ≤ C*w^2 := by
  obtain ⟨C,hc,hC⟩ := phase_bound (a:=fun i => B.cut i - A.j)
    (fun i => E.core.sub_mem (B.cut_mem i) A.current) (B.cut_band A ha) univ
  exact ⟨C,hc,fun k r w => by
    rw [cutSum,phaseSum,sum_smul,← sum_sub_distrib]
    simpa only [smul_sub] using hC k r w⟩

end Balance
end Kpz.ThermalTransport.Equilibrium
