module

public import Squeezing.GraphDynamicsXXZ

@[expose] public section

/-!
# Uniformly weak nonuniform bonds and signed dimer exchange
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


open GraphEnergy GraphCost
open Filter
open scoped Topology
variable {b : ℝ} {x z : Mat N}

/-- One simple sufficient hypothesis for a bounded graph cost. -/
structure Flat (x : Mat N) (b : ℝ) : Prop where
  symm : x.IsSymm
  center : ∀ i, ∑ j, x i j = 0
  bound : ∀ i j, |x i j| ≤ b/N

namespace Flat

theorem zero (N : ℕ) (hb : 0 ≤ b) : Flat (0:Mat N) b := by
  exact ⟨Matrix.isSymm_zero,by simp,fun _ _ => by simpa using div_nonneg hb (Nat.cast_nonneg N)⟩

theorem neg (h : Flat x b) : Flat (-x) b := by
  refine ⟨h.symm.neg,fun i => ?_,fun i j => ?_⟩
  · simp only [Matrix.neg_apply,Finset.sum_neg_distrib,h.center,neg_zero]
  rw [Matrix.neg_apply,abs_neg]
  exact h.bound i j

theorem upper (h : Flat x b) (hn : 0 < N) : Upper x b := by
  refine ⟨h.symm,h.center,?_⟩
  have hr (i : Fin N) : ∑ j, (b • uniform N) i j = b := by
    simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,uniform_rows hn,mul_one]
  apply matrix_comparison h.symm ((uniform_symm N).smul b) hr
  intro v i j
  rw [Matrix.smul_apply,smul_eq_mul,uniform_apply,←div_eq_mul_inv]
  obtain ⟨hl,hu⟩ := abs_le.mp (h.bound i j)
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (v i+v j)),
    mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (v i-v j))]

theorem bounded (h : Flat x b) (hn : 0 < N) : Bounded x b := ⟨h.upper hn,h.neg.upper hn⟩

theorem diag (h : Flat x b) (hn : 0 < N) : GraphEnergy.diag x ≤ b := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h.bound i i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem frob (h : Flat x b) (hn : 0 < N) : GraphEnergy.frob x ≤ b^2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have ht (i j : Fin N) : (x i j)^2 ≤ (b/N)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.bound i j) 2
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => ht i j).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem cost_bound (hx : Flat x b) (hz : Flat z b) (hn : 0 < N) :
    cost x x z ≤ 1+3*(b^2+b) := by
  unfold cost
  linarith only [hx.diag hn,hx.frob hn,hz.diag hn,hz.frob hn]

theorem scale (h : Flat x 1) {ε : ℝ} (hb : |ε| ≤ b) : Flat (ε • x) b := by
  refine ⟨h.symm.smul ε,fun i => ?_,fun i j => ?_⟩
  · simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,h.center,mul_zero]
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul]
  apply (mul_le_mul hb (h.bound i j) (abs_nonneg _) ((abs_nonneg _).trans hb)).trans_eq
  ring

end Flat

def dimer : Parameters where
  J := 1
  δ := 31/32
  B := 1/32
  κ := 15/32
  M := 0
  gap := by norm_num
  upper := by norm_num
  bound := by norm_num
  negative := by norm_num
  positive := le_rfl

def paired {E : Type*} [Fintype E] (u v : E → Fin N) : Op N :=
  network u v (fun _ => -(15/32))

theorem dimer_bonds {E : Type*} [Fintype E] {u v : E → Fin N} {ε : ℝ}
    (hn : 0 < N) (hm : Matching u v) (hx : Flat x 1) (hε : |ε| ≤ 1/32) :
    Admissible dimer (paired u v) (ε • x) 0 := by
  have ht := (hx.scale hε).bounded hn
  have hz := (Flat.zero N (by norm_num : (0:ℝ) ≤ 1/32)).bounded hn
  have he : dimer.J-dimer.δ = 1/32 := by norm_num [dimer]
  refine ⟨hn,?_,he.symm ▸ ht.1,he.symm ▸ hz.1,ht,hz⟩
  apply exchange_network
  · exact hm.degree_le dimer.negative fun _ => by norm_num [dimer]
  exact hm.degree_le dimer.positive fun _ => by norm_num [dimer]


variable {n : ℕ → ℕ} {K : ∀ k, Op (n k+2)} {w : ∀ k, Mat (n k+2)}
    {E : ℕ → Type} [∀ k, Fintype (E k)] {u v : ∀ k, E k → Fin (n k+2)}
    {ε : ℝ}

theorem sharp_of_bound (hn : Tendsto n atTop atTop) {R : ℕ → ℝ} {c : ℝ}
    (h : ∀ᶠ k in atTop, 0 ≤ R k ∧ R k ≤ c) : Sharp n R := by
  have ht := (tendsto_const_nhds (x:=c)).div_atTop
    (Real.tendsto_sqrt_atTop.comp (scale_top hn))
  exact squeeze_zero' (h.mono fun _ hk => div_nonneg hk.1 (Real.sqrt_nonneg _))
    (h.mono fun _ hk => div_le_div_of_nonneg_right hk.2 (Real.sqrt_nonneg _)) ht

/-- Dimer lengths, positions and the number of paired sites are arbitrary. -/
theorem dimer_graphs (hn : Tendsto n atTop atTop) (hm : ∀ k, Matching (u k) (v k))
    (hw : ∀ k, Flat (w k) 1) (hε : |ε| ≤ 1/32) :
    Graphs dimer (fun k => paired (u k) (v k)) (fun k => ε • w k) (fun _ => 0) ∧
      Sharp n (budget (fun k => ε • w k) (fun _ => 0)) := by
  refine ⟨⟨hn,Eventually.of_forall fun k => dimer_bonds (by omega) (hm k) (hw k) hε⟩,
    sharp_of_bound (c:=1+3*((1/32)^2+1/32)) hn (Eventually.of_forall fun k =>
      ⟨(cost_pos _ _ _).le,?_⟩)⟩
  exact ((hw k).scale hε).cost_bound (Flat.zero _ (by norm_num)) (by omega)

def dimerModel {E : Type*} [Fintype E] (u v : E → Fin N) (ε : ℝ) (w : Mat N) : Op N :=
  model (paired u v) 1 1 (ε • w) 0

theorem dimer_minimum (hn : Tendsto n atTop atTop) (hm : ∀ k, Matching (u k) (v k))
    (hw : ∀ k, Flat (w k) 1) (hε : |ε| ≤ 1/32) {C : ℝ} (hc : 0 < C) :
    Tendsto (fun k => OAT.particles (n k)^(2/3:ℝ) *
      best (quench (dimerModel (u k) (v k) ε (w k))) C) atTop
      (𝓝 ((3:ℝ)^(2/3:ℝ)/2)) := by
  obtain ⟨hg,hs⟩ := dimer_graphs hn hm hw hε
  exact hg.minimum one_ne_zero hs hc

end Squeezing.GraphDynamics
