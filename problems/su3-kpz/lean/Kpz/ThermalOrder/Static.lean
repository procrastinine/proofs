import Kpz.ThermalOrder.Pairs

/-!
# Inverting the static covariance

The covariance at zero momentum is a strictly positive form on the span of independent charges with mean zero. Hence each vector of coefficients is the image of another one.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.Rows
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι : Type} [Fintype ι] {D : ι → One d}

/-- The limiting state of the open chains with a given conserved field. -/
def _root_.Kpz.ThermalState.Admissible.limit (h : Admissible η ψ) (β : ℝ) : GibbsLimit η β ψ := GibbsLimit.polar η β h.conserved h.herm

/-- The trace of a matrix on one site vanishes if its mean vanishes without a field on a chain of one site. -/
theorem trace_of_mean {q : One d} (h : gibbs (η.HZ 0 (0+1)) β (loc 0 q) = 0) : trace q = 0 := by
  have hH : η.HZ 0 (0+1) = 0 := by rw [Kpz.Yangian.HZ_bonds,univ_eq_empty,sum_empty]
  have h₂ : gibbs (0 : Obs d 1) β (loc 0 q) = gibbs (0 : Obs d 1) 0 (loc 0 q) := by simp [gibbs,partition,weight]
  rw [hH,h₂,gibbs_zero_beta,div_eq_zero_iff,or_iff_left (by exact_mod_cast Fintype.card_ne_zero)] at h
  have h₃ : ntr q = 0 := by
    rw [← Kpz.Yangian.ntr_loc (0 : Fin 1) q,ntr,h,mul_zero]
  rw [ntr,mul_eq_zero] at h₃
  exact h₃.resolve_left (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))

omit [Fintype ι] in
/-- Conserved charges with mean zero in the thermal state without a field. -/
theorem Charges.plain (h₁ : ∀ i, (D i)ᴴ = D i) (h₂ : ∀ i, η.Conserves (D i)) (h₃ : ∀ i n (x : Fin (n+1)), gibbs (η.HZ 0 (n+1)) β (loc x (D i)) = 0) : Charges η β 0 D where
  field := Admissible.zero η
  traceless i := trace_of_mean (h₃ i 0 0)
  herm := h₁
  conserved := h₂
  zero i n x := by rw [fieldEnergy_zero,gibbs_scale]; exact h₃ i n x

theorem density_sum (v : ι → ℝ) (D : ι → One d) : spinDensity (∑ a, (v a:ℂ)•D a) = ∑ a, (v a:ℂ)•spinDensity (D a) := by
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]
  change qv _ 0 = ∑ a, (v a:ℂ)•qv (D a) 0
  simp only [qv,Kpz.Lax.loc_sum,Kpz.Lax.loc_smul,Kpz.Setting.emb_sum,Kpz.Setting.emb_smul]

/-- The covariance as a series of inner products. -/
theorem covariance_inner (G : GibbsLimit η β ψ) (p q : One d) : covariance₀ G p q = ∑' m : ℤ, (⟪G.form.embed (spinDensity p),G.form.T m (G.form.embed (spinDensity q))⟫_ℂ).re := by
  simp only [covariance₀,G.form.T_embed,G.inner_embed]

theorem covariance_summable (G : GibbsLimit η β ψ) (p q : One d) : Summable fun m : ℤ => (⟪G.form.embed (spinDensity p),G.form.T m (G.form.embed (spinDensity q))⟫_ℂ).re := by
  have h := Complex.hasSum_re (G.pairing_summable 0 (spinDensity p) (spinDensity q)).hasSum
  refine h.summable.congr fun m => ?_
  rw [G.form.T_embed,G.inner_embed]
  simp [ph]

theorem covariance_form (G : GibbsLimit η β ψ) (v : ι → ℝ) : G.susceptibility (∑ a, (v a:ℂ)•D a) = ∑ a, v a*∑ e, covariance₀ G (D a) (D e)*v e := by
  change covariance₀ G _ _ = _
  have hs (a e : ι) := (covariance_summable G (D a) (D e)).mul_left (v a*v e)
  rw [covariance_inner]
  calc _ = ∑' m : ℤ, ∑ a, ∑ e, v a*v e*(⟪G.form.embed (spinDensity (D a)),G.form.T m (G.form.embed (spinDensity (D e)))⟫_ℂ).re := by
        refine tsum_congr fun m => ?_
        rw [density_sum,map_sum,map_sum,sum_inner,Complex.re_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [inner_sum,Complex.re_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [map_smul,map_smul,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
        ring
    _ = ∑ a, ∑ e, ∑' m : ℤ, v a*v e*(⟪G.form.embed (spinDensity (D a)),G.form.T m (G.form.embed (spinDensity (D e)))⟫_ℂ).re := by
        rw [Summable.tsum_finsetSum fun a _ => summable_sum fun e _ => hs a e]
        exact sum_congr rfl fun a _ => Summable.tsum_finsetSum fun e _ => hs a e
    _ = _ := by
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [tsum_mul_left,covariance_inner]
        ring

theorem Charges.solve (h : Charges η β ψ D) (hD : LinearIndependent ℝ D) (G : GibbsLimit η β ψ) (y : ι → ℝ) : ∃ B : ι → ℝ, ∀ a, 2*∑ e, covariance₀ G (D a) (D e)*B e = y a := by
  classical
  let M : Matrix ι ι ℝ := fun a e => covariance₀ G (D a) (D e)
  have hi : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have h₁ : (∑ a, (v a:ℂ)•D a) ≠ 0 := by
      intro h₂
      refine hne (funext fun a => ?_)
      exact Fintype.linearIndependent_iff.mp hD v (by simpa only [Complex.coe_smul] using h₂) a
    have h₂ : trace (∑ a, (v a:ℂ)•D a) = 0 := by
      rw [trace_sum]
      exact sum_eq_zero fun a _ => by rw [trace_smul,h.traceless,smul_zero]
    have h₃ := G.susceptibility_positive _ h₂ h₁
    rw [covariance_form] at h₃
    refine h₃.ne' (sum_eq_zero fun a _ => ?_)
    have := congrFun hv a
    change ∑ e, covariance₀ G (D a) (D e)*v e = 0 at this
    rw [this,mul_zero]
  obtain ⟨B,hB⟩ := LinearMap.injective_iff_surjective.mp hi fun a => y a/2
  refine ⟨B,fun a => ?_⟩
  have := congrFun hB a
  change ∑ e, covariance₀ G (D a) (D e)*B e = y a/2 at this
  rw [this]
  ring

end Kpz.ThermalOrder
