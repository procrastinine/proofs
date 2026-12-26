import Kpz.Fluctuation.Prefix
import Kpz.CurrentBound.OneRowInputs

/-!
# Approximation by bounded spin observables

We use mean square error at the product trace to compare observables
on the same finite chain. Approximations can be combined without a
bound on the operator norm of the target, except for multiplication
where one of the two factors must be bounded.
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

variable {X Y : Window d L}

def Reach (X : Window d L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Window d L, Basic A ∧ ∀ᶠ N in atTop, nrmA (X N-A N) < ε

omit [NeZero d] in
lemma size_nonneg (A : ChainOp d n) : 0 ≤ nrmA A := Real.sqrt_nonneg _

lemma size_add (A B : ChainOp d n) : nrmA (A+B) ≤ nrmA A + nrmA B := by
  simpa only [← emb_add,norm_emb] using norm_add_le (emb 0 n A) (emb 0 n B)

lemma size_smul (c : ℂ) (A : ChainOp d n) : nrmA (c • A) = ‖c‖ * nrmA A := by
  rw [← norm_emb 0,emb_smul,norm_smul,norm_emb]

omit [NeZero d] in
lemma size_adj (A : ChainOp d n) : nrmA Aᴴ = nrmA A := by
  rw [nrmA,nrmA,conjTranspose_conjTranspose,Matrix.trace_mul_comm]

lemma size_op (A : ChainOp d n) : nrmA A ≤ ‖A‖ := by
  rw [← norm_emb 0]
  exact norm_emb_le _ _

lemma size_dist (A B C : ChainOp d n) : nrmA (A-C) ≤ nrmA (A-B) + nrmA (B-C) :=
  (congrArg nrmA (sub_add_sub_cancel A B C)).symm.le.trans (size_add _ _)

lemma Basic.reach (h : Basic X) : Reach X := by
  intro ε hε
  exact ⟨X,h,Eventually.of_forall fun N => by rw [sub_self,← norm_emb 0,emb_zero,norm_zero]; exact hε⟩

omit [NeZero d] in
lemma Reach.congr (h : Reach X) (he : ∀ᶠ N in atTop, X N = Y N) : Reach Y := by
  intro ε hε
  obtain ⟨A,ha,hA⟩ := h ε hε
  exact ⟨A,ha,(he.and hA).mono fun N h => h.1 ▸ h.2⟩

lemma Reach.close (h : ∀ ε : ℝ, 0 < ε → ∃ Y : Window d L, Reach Y ∧
    ∀ᶠ N in atTop, nrmA (X N-Y N) < ε) : Reach X := by
  intro ε hε
  obtain ⟨Y,hy,hY⟩ := h (ε/2) (half_pos hε)
  obtain ⟨A,ha,hA⟩ := hy (ε/2) (half_pos hε)
  exact ⟨A,ha,(hY.and hA).mono fun N h => (size_dist _ _ _).trans_lt
    ((add_lt_add h.1 h.2).trans_eq (add_halves ε))⟩

lemma Reach.pad (h : Reach X) (R : ℕ → ℕ) :
    Reach (L:=fun N => L N + R N) (fun N => Finite.padR (R N) (X N)) := by
  intro ε hε
  obtain ⟨A,ha,hA⟩ := h ε hε
  refine ⟨_,ha.pad R,hA.mono fun N hN => ?_⟩
  rwa [← map_sub,nrmA_padR]

lemma Reach.add (h : Reach X) (g : Reach Y) : Reach (fun N => X N + Y N) := by
  intro ε hε
  obtain ⟨A,ha,hA⟩ := h (ε/2) (half_pos hε)
  obtain ⟨B,hb,hB⟩ := g (ε/2) (half_pos hε)
  refine ⟨_,ha.add hb,(hA.and hB).mono fun N hN => ?_⟩
  rw [add_sub_add_comm]
  exact (size_add _ _).trans_lt ((add_lt_add hN.1 hN.2).trans_eq (add_halves _))

omit [NeZero d] in
lemma Reach.adj (h : Reach X) : Reach (fun N => (X N)ᴴ) := by
  intro ε hε
  obtain ⟨A,ha,hA⟩ := h ε hε
  refine ⟨_,ha.adj,hA.mono fun N hN => ?_⟩
  rwa [← conjTranspose_sub,size_adj]

lemma Reach.smul (h : Reach X) (c : ℂ) : Reach (fun N => c • X N) := by
  intro ε hε
  obtain ⟨A,ha,hA⟩ := h (ε/(‖c‖+1)) (by positivity)
  refine ⟨_,ha.smul c,hA.mono fun N hN => ?_⟩
  rw [← smul_sub,size_smul]
  linarith [(lt_div_iff₀ (by positivity)).mp hN,size_nonneg (X N-A N)]

lemma Reach.sub (h : Reach X) (g : Reach Y) : Reach (fun N => X N - Y N) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

lemma reach_one : Reach (fun _ => 1 : Window d L) := Basic.one.reach

lemma reach_zero : Reach (fun _ => 0 : Window d L) := by
  simpa only [zero_smul] using (reach_one (L:=L) (d:=d)).smul 0

lemma reach_sum {ι : Type} (s : Finset ι) {F : ι → Window d L}
    (h : ∀ i ∈ s, Reach (F i)) : Reach (fun N => ∑ i ∈ s, F i N) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [sum_empty] using (reach_zero (L:=L) (d:=d))
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))


lemma Reach.mul (h : Reach X) (g : Reach Y) (hc : Controlled X) :
    Reach (fun N => X N * Y N) := by
  intro ε hε
  obtain ⟨c,hc,hC⟩ := hc
  obtain ⟨B,hb,hB⟩ := g (ε/2/c) (by positivity)
  obtain ⟨b,hb',hbB⟩ := hb.controlled
  obtain ⟨A,ha,hA⟩ := h (ε/2/b) (by positivity)
  refine ⟨_,ha.mul hb,?_⟩
  filter_upwards [hC,hA,hB,hbB] with N h₁ h₂ h₃ h₄
  refine (size_dist _ (X N * B N) _).trans_lt ?_
  rw [← Matrix.mul_sub,← Matrix.sub_mul]
  exact (add_lt_add
    ((nrmA_mul_left_le _ _).trans_lt ((mul_le_mul_of_nonneg_right h₁ (size_nonneg _)).trans_lt
      ((lt_div_iff₀' hc).mp h₃)))
    ((nrmA_mul_right_le _ _).trans_lt ((mul_le_mul_of_nonneg_left h₄ (size_nonneg _)).trans_lt
      ((lt_div_iff₀ hb').mp h₂)))).trans_eq (add_halves _)

lemma Reach.smul_limit (h : Reach X) {c : ℕ → ℂ} {z : ℂ} (hc : Tendsto c atTop (𝓝 z)) :
    Reach (fun N => c N • X N) := by
  have hr : Reach (fun N => c N • 1 : Window d L) := by
    intro ε hε
    refine ⟨_,Basic.one.smul z,?_⟩
    filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with N hN
    rwa [← sub_smul,size_smul,nrmA_one,mul_one,← dist_eq_norm]
  have hb : Controlled (fun N => c N • 1 : Window d L) := by
    refine ⟨‖z‖+1,by positivity,?_⟩
    filter_upwards [hc.norm.eventually (gt_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))] with N hN
    rw [norm_smul,norm_one,mul_one]
    exact hN.le
  simpa only [Matrix.smul_mul,one_mul] using hr.mul h hb

lemma reach_fixed {K W B : Window d L} (hb : Reach B) (hk : Reach K)
    {r b : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hB : ∀ᶠ N in atTop, ‖B N‖ ≤ b)
    (hK : ∀ᶠ N in atTop, ‖K N‖ ≤ r) (hw : ∀ᶠ N in atTop, W N = B N + K N * W N) :
    Controlled W ∧ Reach W := by
  let c := |b|/(1-r)+1
  have hc : 0 < c := by unfold c; have := sub_pos.mpr hr'; positivity
  have hW : ∀ᶠ N in atTop, ‖W N‖ ≤ c := by
    filter_upwards [hB,hK,hw] with N h₁ h₂ h₃
    have h₄ := (congrArg norm h₃).le.trans ((norm_add_le _ _).trans
      (add_le_add h₁ ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))))
    refine le_trans ?_ (show |b|/(1-r) ≤ c from le_add_of_nonneg_right zero_le_one)
    rw [le_div_iff₀ (sub_pos.mpr hr')]
    linarith [le_abs_self b]
  have hkc : Controlled K := ⟨1,one_pos,hK.mono fun _ h => h.trans hr'.le⟩
  have h (n : ℕ) : ∃ Y : Window d L, Reach Y ∧ ∀ᶠ N in atTop, nrmA (W N-Y N) ≤ r^n*c := by
    induction n with
    | zero =>
      refine ⟨_,reach_zero,hW.mono fun N hN => ?_⟩
      rw [sub_zero,pow_zero,one_mul]
      exact (size_op _).trans hN
    | succ n ih =>
      obtain ⟨Y,hy,hY⟩ := ih
      refine ⟨_,hb.add (hk.mul hy hkc),?_⟩
      filter_upwards [hK,hw,hY] with N h₁ h₂ h₃
      rw [h₂,add_sub_add_left_eq_sub,← Matrix.mul_sub,pow_succ',mul_assoc]
      exact (nrmA_mul_left_le _ _).trans (mul_le_mul h₁ h₃ (size_nonneg _) hr)
  refine ⟨⟨_,hc,hW⟩,Reach.close fun ε hε => ?_⟩
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const c
  rw [zero_mul] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hε)).exists
  obtain ⟨Y,hy,hY⟩ := h n
  exact ⟨Y,hy,hY.mono fun _ h => h.trans_lt hn⟩


end Kpz.Fluctuation
