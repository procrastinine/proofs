import Kpz.Profile.LimitProjection

/-!
# Scalarization at the left boundary

A sequence of observables becomes independent of the register when,
in normalized Hilbert–Schmidt norm, it approaches the finite projections
of a tracial vector tensored with the identity. An isometric row preserves
this relation. For the auxiliary charge itself, absorption at fresh
sites gives the relation with the charge transported through the cut.
-/
noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] {d : ℕ} [NeZero d]


variable (α d) in
abbrev Family := (n : ℕ) → Matrix (α × Cfg d n) (α × Cfg d n) ℂ

/-- A sequence of register and site observables approaches a tracial
vector supported on sites up to and including zero. -/
structure Approaches (X : Family α d) (v : Hs d) : Prop where
  support : v ∈ HL (Set.Iic 0)
  estimate : Tendsto (fun n => normalizedHS (X n - project α n v)) atTop (𝓝 0)

variable {X Y U : Family α d} {v w : Hs d}

lemma zero_approaches : Approaches (fun _ => 0 : Family α d) 0 := by
  constructor
  · exact Submodule.zero_mem _
  simp only [project_zero,sub_zero,normalizedHS,hn,map_zero,norm_zero,zero_div]
  exact tendsto_const_nhds

lemma Approaches.add (hX : Approaches X v) (hY : Approaches Y w) :
    Approaches (fun n => X n + Y n) (v+w) := by
  refine ⟨Submodule.add_mem _ hX.support hY.support, ?_⟩
  have h := hX.estimate.add hY.estimate
  rw [zero_add] at h
  apply squeeze_zero (fun n => normalizedHS_nonneg _) _ h
  intro n
  rw [project_add, add_sub_add_comm]
  exact normalizedHS_add_le _ _

lemma Approaches.conj (hX : Approaches X v) (hU : ∀ n, U n * (U n)ᴴ = 1)
    (hY : Approaches (fun n => (U n)ᴴ * project α n v * U n) w) :
    Approaches (fun n => (U n)ᴴ * X n * U n) w := by
  refine ⟨hY.support,?_⟩
  have h := hX.estimate.add hY.estimate
  rw [zero_add] at h
  apply squeeze_zero (fun n => normalizedHS_nonneg _) _ h
  intro n
  specialize hU n
  have e := normalizedHS_add_le ((U n)ᴴ * (X n - project α n v) * U n)
    ((U n)ᴴ * project α n v * U n - project α n w)
  rw [normalizedHS_conj hU, Matrix.mul_sub, Matrix.sub_mul,sub_add_sub_cancel] at e
  exact e

variable [Nonempty α]

lemma Approaches.norm_limit (hX : Approaches X v) :
    Tendsto (fun n => normalizedHS (X n)) atTop (𝓝 ‖v‖) := by
  have h : Tendsto (fun n => normalizedHS (project α n v)) atTop (𝓝 ‖v‖) := by
    simp_rw [norm_project]
    exact (tendsto_EL hX.support).norm
  have hm := h.sub hX.estimate
  have hp := h.add hX.estimate
  rw [sub_zero] at hm
  rw [add_zero] at hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hm hp
  · intro n
    rw [sub_le_iff_le_add]
    have e := normalizedHS_add_le (X n) (project α n v - X n)
    rw [add_sub_cancel] at e
    convert e using 2
    rw [normalizedHS,normalizedHS,hn,hn,map_sub,map_sub,norm_sub_rev]
  · intro n
    simpa only [add_sub_cancel] using normalizedHS_add_le
      (project α n v) (X n - project α n v)

lemma Approaches.pair_limit (hX : Approaches X v) (hY : Approaches Y w) :
    Tendsto (fun n => tauA ((X n)ᴴ * Y n)) atTop (𝓝 ⟪v,w⟫_ℂ) := by
  have hp : Tendsto (fun n => tauA ((project α n v)ᴴ * project α n w)) atTop
      (𝓝 ⟪v,w⟫_ℂ) := by
    simp_rw [project_pair]
    exact (tendsto_EL hX.support).inner (tendsto_EL hY.support)
  have hs : Tendsto (fun n => normalizedHS (project α n v)) atTop (𝓝 ‖v‖) := by
    simp_rw [norm_project]
    exact (tendsto_EL hX.support).norm
  apply hp.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (show Tendsto (fun n => normalizedHS (X n - project α n v) * normalizedHS (Y n) +
      normalizedHS (project α n v) * normalizedHS (Y n - project α n w)) atTop (𝓝 0) by
      simpa using (hX.estimate.mul hY.norm_limit).add (hs.mul hY.estimate))
  intro n
  rw [dist_comm,dist_eq_norm]
  have e : tauA ((X n)ᴴ * Y n) - tauA ((project α n v)ᴴ * project α n w) =
      tauA ((X n - project α n v)ᴴ * Y n) +
        tauA ((project α n v)ᴴ * (Y n - project α n w)) := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,tauA_sub,tauA_sub,sub_add_sub_cancel]
  rw [e]
  apply (norm_add_le _ _).trans
  have he (A : Matrix (α × Cfg d n) (α × Cfg d n) ℂ) :
      normalizedHS Aᴴ = normalizedHS A := by rw [normalizedHS,normalizedHS,hn_adjoint]
  refine add_le_add ?_ ?_
  · simpa only [he] using norm_tauA_mul_le ((X n - project α n v)ᴴ) (Y n)
  · simpa only [he] using norm_tauA_mul_le ((project α n v)ᴴ) (Y n - project α n w)

lemma projection_gap (G : Gate α d) {v : Hs d} (hv : v ∈ HL (Set.Iic 0)) (n : ℕ) :
    normalizedHS (G.Ugᴴ * project α n v * G.Ug - project α n (G.Trow v)) ^ 2 =
      ‖EL (Iv (1-(n:ℤ)) n) v‖ ^ 2 - ‖EL (Iv (1-(n:ℤ)) n) (G.Trow v)‖ ^ 2 := by
  have ht : project α n (G.Trow v) = siteHom α (Cfg d n)
      (ptrA (G.Ugᴴ * project α n v * G.Ug)) := by
    rw [project,cutMat,G.toMat_Trow (by simpa using hv)]
    rfl
  have h := hn_sq_pyth (G.Ugᴴ * project α n v * G.Ug)
  rw [← ht] at h
  rw [← norm_project (α := α),← norm_project (α := α),
    ← normalizedHS_conj (G.Ug_unitary (r := n)).2 (project α n v)]
  simp only [normalizedHS,div_pow,h,add_div,add_sub_cancel_right]

lemma site_approaches (G : Gate α d) (hG : ∀ x, ‖G.Trow x‖ = ‖x‖)
    {v : Hs d} (hv : v ∈ HL (Set.Iic 0)) :
    Approaches (fun n => G.Ugᴴ * project α n v * G.Ug) (G.Trow v) := by
  refine ⟨G.Trow_mem_Iic hv,?_⟩
  have h := (((tendsto_EL hv).norm.pow 2).sub
    ((tendsto_EL (G.Trow_mem_Iic hv)).norm.pow 2)).sqrt
  rw [hG,sub_self,Real.sqrt_zero] at h
  exact h.congr fun n => by
    rw [← projection_gap G hv n,Real.sqrt_sq (normalizedHS_nonneg _)]

lemma charge_approaches {G : Gate α d} {Q : Matrix α α ℂ} {q : Matrix (Fin d) (Fin d) ℂ}
    {lam : ℂ} (h : G.ChargeGate Q q lam) {C c L : ℝ} (ha : G.Absorbs C c L)
    (hc : 0 < c) (hL : 0 < L) :
    Approaches (fun n => G.Ugᴴ * auxHom α (Cfg d n) Q * G.Ug) (G.bn Q 0) := by
  refine ⟨G.bn_mem _,?_⟩
  have hzero : Tendsto (fun n : ℕ => C * Real.exp (-(c * n / L)) * normalizedHS Q)
      atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop hc).atTop_div_const hL))
    simpa only [Function.comp_def,mul_zero,zero_mul] using
      (he.const_mul C).mul_const (normalizedHS Q)
  apply squeeze_zero (fun n => normalizedHS_nonneg _) _ hzero
  intro n
  have hA := ha n (lk n n) (lk_nodup _) (auxHom α (Cfg d n) Q)
    (fun j _ a b => aux_site_comm _ _)
  rw [← G.Uk_eq_Ul,G.Uk_eq_Ug,lk_length n le_rfl] at hA
  rw [project,cutMat_bn h,← norm_auxiliary (β := Cfg d n) Q]
  rw [normalizedHS,normalizedHS,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hA (Real.sqrt_nonneg _)

end Kpz.Profile.Cut
