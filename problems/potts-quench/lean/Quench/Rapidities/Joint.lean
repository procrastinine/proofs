module

public import Quench.Rapidities.Analytic

/-!
# Joint limits of the counting function at finite points and at infinity
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {ι : Type*} {l : Filter ι} {γ : ℝ} {p : ℝ × ℝ}
  {G X : ι → ℝ} {P : ι → ℝ × ℝ} {U : ι → Fin n → ℝ}

theorem angle_limit (hg : Tendsto G l (𝓝 γ)) (hx : Tendsto X l (𝓝 x))
    (h₀ : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    Tendsto (fun i => phaseAngle (G i) a (X i)) l (𝓝 (phaseAngle γ a x)) :=
  by
    have ht := (phaseAngle_analytic (p := (γ,x)) analyticAt_fst analyticAt_snd
      h₀ ha hb).continuousAt.tendsto.comp (hg.prodMk_nhds hx)
    simpa only [Function.comp_def] using ht

theorem density_limit (hg : Tendsto G l (𝓝 γ)) (hx : Tendsto X l (𝓝 x))
    (h₀ : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    Tendsto (fun i => phaseDensity (G i) a (X i)) l (𝓝 (phaseDensity γ a x)) :=
  by
    have ht := (phaseDensity_analytic (p := (γ,x)) analyticAt_fst analyticAt_snd
      h₀ ha hb).continuousAt.tendsto.comp (hg.prodMk_nhds hx)
    simpa only [Function.comp_def] using ht

theorem ray_limit (hg : Tendsto G l (𝓝 γ)) (hu : Tendsto U l (𝓝 u))
    (hx : Tendsto X l (𝓝 x)) (h : γ ∈ Set.Icc 0 (π/2)) :
    Tendsto (fun i => ray (G i) (U i) (X i)) l (𝓝 (ray γ u x)) :=
  ((angle_limit hg hx h.1 (by norm_num : (0:ℝ) < 1/2)
    (by linarith [h.2,pi_pos])).const_mul (2*(n:ℝ))).sub
      (tendsto_finsetSum Finset.univ fun j _ => angle_limit hg
        (hx.sub (tendsto_pi_nhds.mp hu j)) h.1 one_pos (by linarith [h.2]))

theorem derivative_limit (hg : Tendsto G l (𝓝 γ)) (hu : Tendsto U l (𝓝 u))
    (hx : Tendsto X l (𝓝 x)) (h : γ ∈ Set.Icc 0 (π/2))
    (hr : ∀ᶠ i in l, G i ∈ Set.Icc 0 (π/2)) :
    Tendsto (fun i => deriv (ray (G i) (U i)) (X i)) l (𝓝 (deriv (ray γ u) x)) := by
  rw [(ray_deriv h u x).deriv]
  refine (((density_limit hg hx h.1 (by norm_num : (0:ℝ) < 1/2)
    (by linarith [h.2,pi_pos])).const_mul (2*(n:ℝ))).sub
      (tendsto_finsetSum Finset.univ fun j _ => density_limit hg
        (hx.sub (tendsto_pi_nhds.mp hu j)) h.1 one_pos (by linarith [h.2]))).congr' ?_
  exact hr.mono fun i hi => (ray_deriv hi (U i) (X i)).deriv.symm

theorem angle_mono (h₀ : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    Monotone (phaseAngle γ a) :=
  monotone_of_deriv_nonneg (fun x => (phaseAngle_deriv h₀ ha hb x).differentiableAt)
    (fun x => by rw [(phaseAngle_deriv h₀ ha hb x).deriv];exact phaseDensity_nonneg h₀ ha hb x)

/-- The limiting angle is approached uniformly in a moving parameter,
including at the rational endpoint `γ=0`. -/
theorem angle_top_joint (hg : Tendsto G l (𝓝 γ)) (hx : Tendsto X l atTop)
    (h₀ : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π)
    (hr : ∀ᶠ i in l, 0 ≤ G i ∧ 2*G i*a ≤ π) :
    Tendsto (fun i => phaseAngle (G i) a (X i)) l (𝓝 (1/2 - γ*a/π)) := by
  refine tendsto_order.mpr ⟨fun s hs => ?_,fun s hs => ?_⟩
  · obtain ⟨y,hy⟩ := ((phaseAngle_top h₀ ha hb).eventually (lt_mem_nhds hs)).exists
    have ht := angle_limit hg (tendsto_const_nhds (x := y)) h₀ ha hb
    filter_upwards [ht.eventually (lt_mem_nhds hy),hr,hx.eventually (eventually_ge_atTop y)]
      with i hi hi' hi''
    exact hi.trans_le ((angle_mono hi'.1 ha hi'.2) hi'')
  have ht := ((hg.mul_const a).div_const π).const_sub (1/2)
  filter_upwards [ht.eventually (gt_mem_nhds hs),hr] with i hi hi'
  exact ((angle_mono hi'.1 ha hi'.2).ge_of_tendsto
    (phaseAngle_top hi'.1 ha hi'.2) _).trans_lt hi

theorem ray_top_joint (hg : Tendsto G l (𝓝 γ)) (hu : Tendsto U l (𝓝 u))
    (hx : Tendsto X l atTop) (h : γ ∈ Set.Icc 0 (π/2))
    (hr : ∀ᶠ i in l, G i ∈ Set.Icc 0 (π/2)) :
    Tendsto (fun i => ray (G i) (U i) (X i)) l (𝓝 ((n:ℝ)/2)) := by
  have he (j : Fin n) : Tendsto (fun i => X i - U i j) l atTop := by
    simp_rw [sub_eq_add_neg]
    exact hx.atTop_add (tendsto_pi_nhds.mp hu j).neg
  have ht := ((angle_top_joint hg hx h.1 (by norm_num : (0:ℝ) < 1/2)
    (by linarith [h.2,pi_pos]) (hr.mono fun _ hi => ⟨hi.1,by linarith [hi.2,pi_pos]⟩)
    ).const_mul (2*(n:ℝ))).sub (tendsto_finsetSum Finset.univ fun j _ =>
      angle_top_joint hg (he j) h.1 one_pos (by linarith [h.2])
        (hr.mono fun _ hi => ⟨hi.1,by linarith [hi.2]⟩))
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  convert ht using 2
  · rfl
  ring

theorem ray_bot_joint (hg : Tendsto G l (𝓝 γ)) (hu : Tendsto U l (𝓝 u))
    (hx : Tendsto X l atBot) (h : γ ∈ Set.Icc 0 (π/2))
    (hr : ∀ᶠ i in l, G i ∈ Set.Icc 0 (π/2)) :
    Tendsto (fun i => ray (G i) (U i) (X i)) l (𝓝 (-(n:ℝ)/2)) := by
  have ht := (ray_top_joint hg hu.neg (tendsto_neg_atBot_atTop.comp hx) h hr).neg
  rw [← neg_div] at ht
  refine ht.congr fun i => ?_
  have he (j : Fin n) : -X i - (-U i) j = -(X i-U i j) := by rw [Pi.neg_apply];ring
  simp only [Function.comp_apply,ray,counting,he,phaseAngle_odd _ _ _,sum_neg_distrib]
  ring

end Quench.Bethe
end
