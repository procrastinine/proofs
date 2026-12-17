import Kpz.ThermalTransport.Boundary
import Kpz.ThermalTransport.FiniteBoundary

/-!
# Thermal bounds for the boundary operations

Both site erasure and commutation with a bond are bounded uniformly in
their position. The proof passes a finite-volume variance inequality
to the thermodynamic limit for each fixed local input.
-/

noncomputable section
open Filter Kpz.Rows Kpz.Lax Kpz.Setting Kpz.Singlet Kpz.ThermalState
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

theorem inBox_eraseSite (x : ℤ) (a : Loc d) :
    ∀ᶠ n in atTop, ∃ i : Fin (edges n+1),
      inBox n 0 (eraseSite x a) = (siteMU i).ptr (inBox n 0 a) := by
  obtain ⟨r,hr⟩ := a.2
  filter_upwards [eventually_ge_atTop (r+x.natAbs)] with n hn
  let i : Fin (edges n+1) := ⟨(x+n+1).toNat,by unfold edges; omega⟩
  refine ⟨i,?_⟩
  have hi : 0-(n+1:ℤ)+(i.val:ℤ) = x := by unfold i; simp only; omega
  have hm : (a:Hs d) ∈ HL (Iv (0-(n+1:ℤ)) (edges n+1)) :=
    HL_mono (Iv_subset (by omega) (by unfold edges; push_cast; omega)) hr
  unfold inBox
  rw [← toMat_emb (0-(n+1:ℤ)) ((siteMU i).ptr _),emb_ptr,emb_eq_of_mem hm,hi]
  rfl

theorem inBox_singleBond (η : Bond d) (x : ℤ) (a : Loc d) :
    ∀ᶠ n in atTop,
      inBox n 0 (singleBond η x a) =
        η.bondF (0-(n+1:ℤ)) (edges n+1) x * inBox n 0 a -
          inBox n 0 a * η.bondF (0-(n+1:ℤ)) (edges n+1) x := by
  obtain ⟨r,hr⟩ := a.2
  filter_upwards [eventually_ge_atTop (r+x.natAbs)] with n hn
  have hm : (a:Hs d) ∈ HL (Iv (0-(n+1:ℤ)) (edges n+1)) :=
    HL_mono (Iv_subset (by omega) (by unfold edges; push_cast; omega)) hr
  change toMat _ _ (adB η x (a:Hs d)) = _
  rw [adB_eq_Kb η hm (by unfold edges; push_cast; constructor <;> omega),
    Bond.Kb,toMat_emb]
  rfl

namespace GibbsLimit

variable (G : GibbsLimit η β)

theorem tendsto_variance (a : Loc d) :
    Tendsto (fun n => (covariance (chainH η n) (inBox n 0 a) (inBox n 0 a) β).re)
      atTop (𝓝 (‖G.form.embed a‖^2)) := by
  have ht := (Complex.continuous_re.tendsto _).comp (G.converges a a 0)
  rw [← G.inner_embed,inner_self_eq_norm_sq_to_K] at ht
  simpa only [Function.comp_def, RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re] using ht

private theorem from_variance (a b : Loc d) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ᶠ n in atTop,
      (covariance (chainH η n) (inBox n 0 b) (inBox n 0 b) β).re ≤
        L^2 * (covariance (chainH η n) (inBox n 0 a) (inBox n 0 a) β).re) :
    ‖G.form.embed b‖ ≤ L * ‖G.form.embed a‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp
  rw [mul_pow]
  exact le_of_tendsto_of_tendsto (G.tendsto_variance b)
    (tendsto_const_nhds.mul (G.tendsto_variance a)) h

theorem erase_bound (x : ℤ) (a : Loc d) :
    ‖G.form.embed (eraseSite x a)‖ ≤ Weighted.siteCost η β * ‖G.form.embed a‖ := by
  apply G.from_variance _ _ (Weighted.siteCost_nonneg _ _)
  filter_upwards [inBox_eraseSite x a] with n hn
  obtain ⟨i,hi⟩ := hn
  rw [hi]
  exact Weighted.covariance_ptr η β i (inBox n 0 a)

theorem single_bound (x : ℤ) (a : Loc d) :
    ‖G.form.embed (singleBond η x a)‖ ≤ Weighted.bondCost η β * ‖G.form.embed a‖ := by
  apply G.from_variance _ _ (Weighted.bondCost_nonneg _ _)
  filter_upwards [inBox_singleBond η x a] with n hn
  rw [hn]
  exact Weighted.covariance_bond η β (inBox n 0 a) _ _

theorem ends_bound (n : ℕ) (a : Loc d) :
    ‖G.form.embed (Boundary.ends η n a)‖ ≤
      (2*Weighted.bondCost η β) * ‖G.form.embed a‖ := by
  rw [Boundary.ends,LinearMap.add_apply,map_add,mul_assoc,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (G.single_bound _ _) (G.single_bound _ _))

end GibbsLimit
end Kpz.ThermalTransport
