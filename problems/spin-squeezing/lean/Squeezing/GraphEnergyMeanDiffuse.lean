module

public import Squeezing.GraphEnergyMeanGap

@[expose] public section

/-!
# Pressure bounds for diffuse graphs with uniform perturbations

The graph has a symmetric hollow stochastic matrix. A spectral gap
above the nonconstant modes allows a uniform perturbation of either
sign, so the pressure tests the total planar order and the energy.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Filter Layer.Thermal
open scoped Topology

variable {N : ℕ} {P : Mat N} {a b c d e u L q : ℝ}

def perturbed (P : Mat N) (a b : ℝ) := a • P + b • uniform N

def coupling (P : Mat N) (a d : ℝ) := V (a • P) (a • P) (d • P)

theorem split_coupling (P : Mat N) (a d b e : ℝ) :
    V (perturbed P a b) (perturbed P a b) (perturbed P d e) =
      coupling P a d + coupling (uniform N) b e := V_add _ _ _ _ _ _

theorem perturbed_local (hp : Regular P c) (hc : 0 ≤ c) (hn : 0 < N)
    (hM : |a| + |b| ≤ L) : Local (perturbed P a b) L := by
  refine ⟨(hp.symm.smul a).add ((uniform_symm _).smul b),fun i => ?_⟩
  have hh (j) : |perturbed P a b i j| ≤ |a| * P i j + |b| * uniform N i j := by
    rw [perturbed,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    apply (abs_add_le _ _).trans_eq
    rw [abs_mul,abs_mul,abs_of_nonneg (hp.nonneg hc _ _),uniform_apply,
      abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)⁻¹)]
  apply (Finset.sum_le_sum (fun j _ => hh j)).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hp.rows,uniform_rows hn,
    mul_one,mul_one]
  exact hM

theorem perturbed_top (hp : Gap P c) (hn : 0 < N) (ha : 0 ≤ a)
    (hb : -a*c ≤ b) (hL : a+b ≤ L) : Top (perturbed P a b) L := by
  intro v
  exact (top_of_psd (hp.perturb hn ha hb) v).trans
    (mul_le_mul_of_nonneg_right hL (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem frob_uniform (hn : 0 < N) : frob (uniform N) = 1 := by
  rw [←trace_square (uniform_symm N),sq,uniform_square hn,uniform_trace hn]

theorem perturbed_size (P : Mat N) (hn : 0 < N) (a b : ℝ) :
    frob (perturbed P a b) ≤ 2*a^2*frob P + 2*b^2 := by
  have hh (i j : Fin N) :
      (perturbed P a b i j)^2 ≤ 2*a^2*(P i j)^2 + 2*b^2*(uniform N i j)^2 := by
    rw [perturbed,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    linarith only [sq_nonneg (a*P i j-b*uniform N i j)]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => hh i j
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  change frob (perturbed P a b) ≤ 2*a^2*frob P + 2*b^2*frob (uniform N) at hs
  rwa [frob_uniform hn,mul_one] at hs

structure Diffuse {n : ℕ → ℕ} (P : ∀ k, Mat (n k)) (c : ℝ) : Prop where
  growing : Tendsto n atTop atTop
  nonneg : 0 ≤ c
  regular : ∀ᶠ k in atTop, Regular (P k) 0
  gap : ∀ᶠ k in atTop, Gap (P k) c
  small : Tendsto (fun k => frob (P k)/n k) atTop (𝓝 0)

namespace Diffuse
variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} (h : Diffuse P c)
theorem of_upper (hn : Tendsto n atTop atTop) (hc : 0 ≤ c)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0)
    (hg : ∀ᶠ k in atTop, Upper (P k-uniform (n k)) (1-c))
    (hs : Tendsto (fun k => frob (P k)/n k) atTop (𝓝 0)) :
    Diffuse P c := by
  refine ⟨hn,hc,hr,?_,hs⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hg] with k hN hk
  exact spectral_gap hN hk

theorem of_pointwise (hn : Tendsto n atTop atTop) (hc : 0 ≤ c)
    (hr : ∀ᶠ k in atTop, Regular (P k) c)
    (hs : Tendsto (fun k => frob (P k)/n k) atTop (𝓝 0)) :
    Diffuse P c := by
  refine ⟨hn,hc,hr.mono (fun k hk => zero_regular hk hc),?_,hs⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hr] with k hN hk
  exact pointwise_gap hk hN

include h

theorem sizes : Tendsto (fun k => (n k:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.growing

theorem vanishing (a b : ℝ) :
    Tendsto (fun k => frob (perturbed (P k) a b)/n k) atTop (𝓝 0) := by
  have ht := (h.small.const_mul (2*a^2)).add (h.sizes.const_div_atTop (2*b^2))
  rw [mul_zero,zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun k => div_nonneg (frob_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [h.growing.eventually (eventually_gt_atTop 0)] with k hk
  rw [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (perturbed_size _ hk _ _) (Nat.cast_nonneg _)

theorem ceiling (hs : Support u L q)
    (ha : 0 ≤ a) (hb : -a*c ≤ b) (hL : a+b ≤ L)
    (hd : 0 ≤ d) (he : -d*c ≤ e) (hL' : d+e ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Capped (coupling (P k) a d + coupling (uniform (n k)) b e)
      (n k*(q+ε)) := by
  let M := |a| + |b|+(|d| + |e|)
  let D := 3*M/2
  have hM : 0 ≤ M := by unfold M; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  let δ := min 1 (ε/2/(8+D))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hh : (8+D)*δ ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8+D)).mp (min_le_right _ _)
  let x := fun k => perturbed (P k) a b
  let z := fun k => perturbed (P k) d e
  have ht := ((((h.vanishing a b).add (h.vanishing a b)).add
    (h.vanishing d e)).div_const (16*δ^2)).add (h.sizes.const_div_atTop 1)
  simp only [add_zero,zero_div] at ht
  filter_upwards [h.regular,h.gap,h.growing.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (half_pos hε))] with k hk hgap hn hu
  have hn' : (0:ℝ)<n k := by exact_mod_cast hn
  have hx : Local (x k) M := perturbed_local hk le_rfl hn
    (le_add_of_nonneg_right (by positivity))
  have hz : Local (z k) M := perturbed_local hk le_rfl hn
    (le_add_of_nonneg_left (by positivity))
  have tx := perturbed_top hgap hn ha hb hL
  have tz := perturbed_top hgap hn hd he hL'
  rw [←split_coupling]
  intro ρ f
  apply (upper_bound hs hM hx hx hz tx tx tz hδ hδ' _ f).trans
  rw [←add_div,←add_div,div_right_comm,←add_div] at hu
  have hu' := (div_lt_iff₀ hn').mp hu
  change sizeSq (x k) (x k) (z k)/(16*δ^2)+1 < _ at hu'
  change _ + error _ D _ (sizeSq (x k) (x k) (z k)) ≤ _
  unfold error
  linarith only [hu',mul_le_mul_of_nonneg_right hh hn'.le]

end Diffuse

end Squeezing.GraphEnergy.MeanField
