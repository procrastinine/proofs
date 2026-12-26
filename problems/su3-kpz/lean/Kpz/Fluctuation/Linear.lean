import Kpz.Fluctuation.Inclusion

/-!
# Linear operations on strongly convergent fluctuations

To add two measurements we first put them in a common interval.
Strong convergence also gives a uniform bound on the tracial norms,
so scalar coefficients may vary with the scale when they have a limit.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

variable {X Y : ℕ → Hs d}

lemma Strong.add (h : Strong X) (g : Strong Y) : Strong (fun N => X N + Y N) := by
  intro ε hε
  obtain ⟨b,L,F,hb,hL,hF,h₁⟩ := h (ε/2) (half_pos hε)
  obtain ⟨c,R,Z,hc,hR,hZ,h₂⟩ := g (ε/2) (half_pos hε)
  obtain ⟨a,K,A,B,ha,hK,hA,hB,eA,eB⟩ := common_window hb hL hF hc hR hZ
  refine ⟨a,K,_,ha,hK,hA.add hB,?_⟩
  filter_upwards [h₁,h₂] with N hN hN'
  rw [emb_add,eA,eB,add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hN hN').trans_eq (add_halves _))

lemma Strong.smul (h : Strong X) (c : ℂ) : Strong (fun N => c • X N) := by
  intro ε hε
  obtain ⟨b,L,F,hb,hL,hF,h₁⟩ := h (ε/(‖c‖+1)) (by positivity)
  refine ⟨b,L,_,hb,hL,hF.smul c,?_⟩
  filter_upwards [h₁] with N hN
  rw [emb_smul,← smul_sub,norm_smul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _)).trans_lt ((lt_div_iff₀' (by positivity)).mp hN)

lemma Strong.sub (h : Strong X) (g : Strong Y) : Strong (fun N => X N - Y N) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

lemma Strong.bound (h : Strong X) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ‖X N‖ ≤ c := by
  obtain ⟨b,L,F,_,_,hF,h₁⟩ := h 1 one_pos
  obtain ⟨c,hc,hC⟩ := hF.controlled
  refine ⟨1+c,by positivity,?_⟩
  filter_upwards [h₁,hC] with N hN hN'
  exact (norm_le_norm_sub_add (X N) (emb (b N) (L N) (F N))).trans
    (add_le_add hN.le ((norm_emb_le _ _).trans hN'))

lemma Strong.of_small (h : Strong X) (he : Tendsto (fun N => ‖Y N-X N‖) atTop (𝓝 0)) :
    Strong Y := by
  exact Strong.close fun ε hε => ⟨X,h,he.eventually (gt_mem_nhds hε)⟩

lemma Strong.smul_limit (h : Strong X) {c : ℕ → ℂ} {z : ℂ} (hc : Tendsto c atTop (𝓝 z)) :
    Strong (fun N => c N • X N) := by
  obtain ⟨b,hb,hB⟩ := h.bound
  apply (h.smul z).of_small
  have he := (((hc.sub_const z).norm).mul_const b)
  rw [sub_self,norm_zero,zero_mul] at he
  apply squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) _ he
  exact hB.mono fun N hN => by
    rw [← sub_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left hN (norm_nonneg _)

lemma sized_zero : Sized (fun _ => 0) := ⟨0,by
  unfold scale
  simp only [Nat.cast_zero,zero_div]
  exact tendsto_const_nhds⟩

lemma strong_zero : Strong (fun _ => (0 : Hs d)) := by
  simpa only [emb_zero] using (reach_zero (d:=d) (L:=fun _ => 0)).strong (located_const 0) sized_zero

lemma strong_sum {ι : Type} (s : Finset ι) {F : ι → ℕ → Hs d}
    (h : ∀ i ∈ s, Strong (F i)) : Strong (fun N => ∑ i ∈ s, F i N) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [sum_empty] using (strong_zero (d:=d))
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Kpz.Fluctuation
