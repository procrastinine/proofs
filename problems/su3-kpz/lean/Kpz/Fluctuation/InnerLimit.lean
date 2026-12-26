import Kpz.Fluctuation.Polynomial

/-!
# Scalar products of converging fluctuations

The Gaussian formula first gives a norm limit on the bounded
measurement algebra. Approximation in mean square extends it to
every strongly converging sequence, and polarization gives all
mixed scalar products.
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

lemma Basic.norm_limit {F : Window d L} (hF : Basic F) (hL : Sized L) (b : ℕ → ℤ) :
    ∃ a : ℝ, Tendsto (fun N => ‖emb (b N) (L N) (F N)‖) atTop (𝓝 a) := by
  obtain ⟨c,hc⟩ := (hF.adj.mul hF).trace_limit hL
  refine ⟨_,(Complex.continuous_re.continuousAt.tendsto.comp hc).sqrt.congr' (.of_forall fun N => ?_)⟩
  dsimp only [Function.comp_apply]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_emb]
  simp [ntr,Cfg]

theorem Strong.norm_limit (hx : Strong X) :
    ∃ a : ℝ, Tendsto (fun N => ‖X N‖) atTop (𝓝 a) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨b,L,F,_,hL,hF,h⟩ := hx (ε/4) (by positivity)
  obtain ⟨a,ha⟩ := hF.norm_limit hL b
  have hb : ∀ᶠ N in atTop, dist ‖X N‖ a < ε/2 := by
    filter_upwards [h,Metric.tendsto_nhds.mp ha (ε/4) (by positivity)] with N hN he
    exact (dist_triangle _ ‖emb (b N) (L N) (F N)‖ _).trans_lt (by
      rw [Real.dist_eq]
      linarith [abs_norm_sub_norm_le (X N) (emb (b N) (L N) (F N))])
  obtain ⟨n,hn⟩ := eventually_atTop.1 hb
  exact ⟨n,fun i hi j hj => (dist_triangle_right _ _ a).trans_lt (by linarith [hn i hi,hn j hj])⟩

theorem Strong.inner_limit (hx : Strong X) (hy : Strong Y) :
    ∃ z : ℂ, Tendsto (fun N => ⟪X N,Y N⟫_ℂ) atTop (𝓝 z) := by
  obtain ⟨_,h₁⟩ := (hx.add hy).norm_limit
  obtain ⟨_,h₂⟩ := (hx.sub hy).norm_limit
  obtain ⟨_,h₃⟩ := (hx.sub (hy.smul (RCLike.I : ℂ))).norm_limit
  obtain ⟨_,h₄⟩ := (hx.add (hy.smul (RCLike.I : ℂ))).norm_limit
  simp_rw [inner_eq_sum_norm_sq_div_four]
  exact ⟨_,(((h₁.ofReal.pow 2).sub (h₂.ofReal.pow 2)).add
    (((h₃.ofReal.pow 2).sub (h₄.ofReal.pow 2)).mul_const (RCLike.I : ℂ))).div_const 4⟩

lemma Strong.vanishes (hx : Strong X)
    (h : ∃ᶠ N in atTop, X N = 0) : Tendsto (fun N => ‖X N‖) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := hx.norm_limit
  by_cases he : a = 0
  · rwa [he] at ha
  obtain ⟨N,hN,hne⟩ := (h.and_eventually (ha.eventually_ne he)).exists
  exact (hne (by simp [hN])).elim

end Kpz.Fluctuation
