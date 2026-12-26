import Kpz.Ballistic.Interpolation

/-!
# Uniform limits from geometric step estimates

The first two lengths can be exceptional. The estimates below start
at length three, where there is room for a separate boundary and an
interior.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic


structure Rate where
  C : ℝ
  ρ : ℝ
  nonneg : 0 ≤ C
  pos : 0 < ρ
  lt : ρ < 1

namespace Rate
variable (L : Rate)

def Controls (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ‖f (n+1) - f n‖ ≤ L.C * L.ρ^n

def tail (n : ℕ) := L.C * L.ρ^n / (1-L.ρ)

theorem tail_limit : Tendsto L.tail atTop (𝓝 0) := by
  unfold tail; simpa only [mul_zero,zero_div] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one L.pos.le L.lt).const_mul L.C).div_const (1-L.ρ)

variable {L} {f : ℕ → ℂ}

lemma Controls.steps (h : L.Controls f) (n : ℕ) :
    dist (f (n+2)) (f (n+1+2)) ≤ L.C * L.ρ^2 * L.ρ^n := by
  rw [dist_eq_norm,norm_sub_rev,mul_assoc,← pow_add,add_comm 2 n,Nat.add_right_comm n 1 2]
  exact h _ (by omega)

theorem Controls.converges (h : L.Controls f) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f:=fun n => f (n+2)) _ _ L.lt h.steps)
  have ht := (tendsto_add_atTop_iff_nat (f:=f) 2).mp ha
  rw [ht.limUnder_eq]
  exact ht

theorem Controls.error (h : L.Controls f) {n : ℕ} (hn : 2 ≤ n) :
    dist (f n) (limUnder atTop f) ≤ L.tail n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hs := dist_le_of_le_geometric_of_tendsto _ _ L.lt h.steps
    ((tendsto_add_atTop_iff_nat (f:=f) 2).mpr h.converges) m
  rw [mul_assoc,← pow_add] at hs
  rw [add_comm 2 m]
  exact hs.trans_eq (by rw [tail,add_comm m 2])

theorem uniform {ι : Type} {g : ℕ → ι → ℂ} {s : Set ι}
    (h : ∀ x ∈ s, L.Controls fun n => g n x) :
    TendstoUniformlyOn g (fun x => limUnder atTop (fun n => g n x)) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [L.tail_limit.eventually_lt_const hε,eventually_ge_atTop 2] with n hn hn' x hx
  rw [dist_comm]
  exact lt_of_le_of_lt ((h x hx).error hn') hn

theorem derivative (L : Rate) {D : ℝ} (hd : 0 ≤ D) :
    ∃ M : Rate, ∀ (f g k : ℕ → ℝ → ℂ), (∀ n t, HasDerivAt (f n) (g n t) t) →
      (∀ n t, HasDerivAt (g n) (k n t) t) →
      (∀ t, |t| ≤ 2 → L.Controls (fun n => f n t)) →
      (∀ n t, ‖k n t‖ ≤ D*(n+1:ℕ)^2) →
      ∀ x, |x| ≤ 1 → M.Controls (fun n => g n x) := by
  obtain ⟨B,b,hB,hb,hb',h⟩ := Interpolation.increments L.nonneg
    (D:=8*D) (by positivity) L.pos L.lt
  refine ⟨⟨B,b,hB,hb,hb'⟩,fun f g k hf hg hs hk x hx n hn => ?_⟩
  refine h n hn (f (n+1)-f n) (g (n+1)-g n) (k (n+1)-k n)
    (fun t => (hf _ t).sub (hf _ t)) (fun t => (hg _ t).sub (hg _ t))
    (fun t ht => hs t ht n hn) (fun t => ?_) x hx
  refine (norm_sub_le _ _).trans ((add_le_add (hk _ t) (hk _ t)).trans ?_)
  rw [show 8*D*(n:ℝ)^2 = D*(2*(n:ℝ))^2 + D*(2*(n:ℝ))^2 by ring]
  have : (2:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  gcongr <;> linarith

end Rate


theorem limit_derivative {L M : Rate} {f g : ℕ → ℝ → ℂ}
    (h : ∀ n t, HasDerivAt (f n) (g n t) t)
    (hf : ∀ x, |x| ≤ 2 → L.Controls (fun n => f n x))
    (hg : ∀ x, |x| ≤ 1 → M.Controls (fun n => g n x)) :
    HasDerivAt (fun x => limUnder atTop (fun n => f n x))
      (limUnder atTop (fun n => g n 0)) 0 := by
  have hx (x : ℝ) (he : x ∈ Metric.ball (0:ℝ) 1) : |x| ≤ 1 := by
    simpa [Metric.mem_ball,Real.dist_eq] using (Metric.mem_ball.mp he).le
  exact hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball
    (Rate.uniform (g:=g) (fun x he => hg x (hx x he)))
    (.of_forall fun n x _ => h n x)
    (fun x he => (hf _ ((hx x he).trans (by norm_num))).converges)
    (Metric.mem_ball_self one_pos)

end Kpz.Ballistic
