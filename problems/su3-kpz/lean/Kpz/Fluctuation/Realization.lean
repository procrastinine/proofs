import Kpz.Fluctuation.Convergence
import Kpz.TraceState.Pad

/-!
# Comparing local observables before and after a transformation

Two embeddings into a common matrix algebra allow comparison in
the normalized Hilbert–Schmidt norm. They need not have commuting
ranges. Limits of these comparisons preserve the estimates for
products, adjoints and exponentials.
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

section Norms

open scoped Matrix.Norms.Frobenius
omit [Nonempty α] in
lemma hn_frob (A : Mat α) : hn A = ‖A‖ := by
  rw [Kpz.Singlet.frobenius_eq_sqrt,Kpz.Singlet.hs,← hn_sq,Real.sqrt_sq (hn_nonneg _)]

omit [Nonempty α] in
lemma exp_difference {H K : Mat α} (hh : Hᴴ = H) (hk : Kᴴ = K) (t : ℝ) :
    normalizedHS (expI H t-expI K t) ≤ |t| * normalizedHS (H-K) := by
  rw [normalizedHS,normalizedHS,hn_frob,hn_frob,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Kpz.TraceState.norm_expI_sub_le hh hk _) (Real.sqrt_nonneg _)

end Norms

lemma hs_left (X Y : Mat α) : normalizedHS (X*Y) ≤ ‖X‖ * normalizedHS Y := by
  rw [normalizedHS,normalizedHS,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (hn_nonneg _))
  rw [hn_sq,mul_pow,hn_sq]
  exact hs_mul_left_le _ _

lemma hs_right (X Y : Mat α) : normalizedHS (X*Y) ≤ ‖Y‖ * normalizedHS X := by
  rw [normalizedHS,normalizedHS,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (hn_nonneg _))
  rw [hn_sq,mul_pow,hn_sq]
  exact hs_mul_right_le _ _

structure Comparison (d n : ℕ) where
  space : Type
  finite : Fintype space
  dec : DecidableEq space
  inhabited : Nonempty space
  source : ChainOp d n →⋆ₐ[ℂ] Mat space
  target : ChainOp d n →⋆ₐ[ℂ] Mat space

attribute [instance] Comparison.finite Comparison.dec Comparison.inhabited

namespace Comparison

def gap (c : Comparison d n) (X Y : ChainOp d n) :=
  normalizedHS (c.source X - c.target Y)

variable (c : Comparison d n)

omit [NeZero d] in
lemma gap_one : c.gap 1 1 = 0 := by
  rw [gap,map_one,map_one,sub_self,normalizedHS,hn,map_zero,norm_zero,zero_div]

omit [NeZero d] in
lemma gap_adj (X Y : ChainOp d n) : c.gap Xᴴ Yᴴ = c.gap X Y := by
  rw [gap,gap,← star_eq_conjTranspose,← star_eq_conjTranspose Y,map_star,map_star,← star_sub,
    star_eq_conjTranspose,normalizedHS,hn_adjoint,normalizedHS]

omit [NeZero d] in
lemma gap_mul (X Y A B : ChainOp d n) :
    c.gap (X*Y) (A*B) ≤ ‖Y‖ * c.gap X A + ‖A‖ * c.gap Y B := by
  rw [gap,map_mul,map_mul,show c.source X * c.source Y - c.target A * c.target B =
      (c.source X-c.target A)*c.source Y + c.target A*(c.source Y-c.target B) by
        rw [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel]]
  exact (normalizedHS_add_le _ _).trans (add_le_add
    ((hs_right _ _).trans (mul_le_mul_of_nonneg_right
      (NonUnitalStarAlgHom.norm_apply_le c.source Y) (normalizedHS_nonneg _)))
    ((hs_left _ _).trans (mul_le_mul_of_nonneg_right
      (NonUnitalStarAlgHom.norm_apply_le c.target A) (normalizedHS_nonneg _))))

omit [Nonempty α] [NeZero d] in
lemma map_exponential (f : ChainOp d n →⋆ₐ[ℂ] Mat α) (X : ChainOp d n) (t : ℝ) :
    f (expI X t) = expI (f X) t := by
  have hm (A : ChainOp d n) := NormedSpace.map_exp_of_mem_ball (𝕂:=ℂ) f.toAlgHom
    f.toAlgHom.toLinearMap.continuous_of_finiteDimensional A
    ((NormedSpace.expSeries_radius_eq_top ℂ (ChainOp d n)).symm ▸ edist_lt_top _ _)
  change f.toAlgHom (expI X t) = expI (f.toAlgHom X) t
  simp only [expI,← Complex.coe_smul,hm,map_smul]

omit [NeZero d] in
lemma gap_exp {H K : ChainOp d n} (hh : Hᴴ = H) (hk : Kᴴ = K) (t : ℝ) :
    c.gap (expI H t) (expI K t) ≤ |t| * c.gap H K := by
  rw [gap,map_exponential,map_exponential]
  apply exp_difference
  · rw [← star_eq_conjTranspose,← map_star,star_eq_conjTranspose,hh]
  · rw [← star_eq_conjTranspose,← map_star,star_eq_conjTranspose,hk]

end Comparison

/-- The two copies of a local algebra, one before and one after the
transformation, admit joint finite matrix approximations. -/
structure Realized (U : Hs d →L[ℂ] Hs d) : Prop where
  iso : ∀ x, ‖U x‖ = ‖x‖
  compare : ∀ (b : ℤ) (n : ℕ), ∃ c : ℕ → Comparison d n, ∀ X Y : ChainOp d n,
    Tendsto (fun j => (c j).gap X Y) atTop (𝓝 ‖U (emb b n X)-emb b n Y‖)

namespace Realized

variable {U : Hs d →L[ℂ] Hs d} (h : Realized U) (b : ℤ)

include h

lemma on_one (n : ℕ) : U (emb b n 1) = emb b n 1 := by
  obtain ⟨c,hc⟩ := h.compare b n
  have ht := hc 1 1
  simp only [Comparison.gap_one] at ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds))

lemma on_adj (X Y : ChainOp d n) :
    ‖U (emb b n Xᴴ)-emb b n Yᴴ‖ = ‖U (emb b n X)-emb b n Y‖ := by
  obtain ⟨c,hc⟩ := h.compare b n
  exact tendsto_nhds_unique (hc Xᴴ Yᴴ) ((hc X Y).congr fun _ => (Comparison.gap_adj _ _ _).symm)

lemma on_mul (X Y A B : ChainOp d n) :
    ‖U (emb b n (X*Y))-emb b n (A*B)‖ ≤
      ‖Y‖ * ‖U (emb b n X)-emb b n A‖ + ‖A‖ * ‖U (emb b n Y)-emb b n B‖ := by
  obtain ⟨c,hc⟩ := h.compare b n
  exact le_of_tendsto_of_tendsto (hc _ _)
    (((hc X A).const_mul ‖Y‖).add ((hc Y B).const_mul ‖A‖))
    (Eventually.of_forall fun _ => Comparison.gap_mul _ _ _ _ _)

lemma on_exp {H K : ChainOp d n} (hh : Hᴴ = H) (hk : Kᴴ = K) (t : ℝ) :
    ‖U (emb b n (expI H t))-emb b n (expI K t)‖ ≤
      |t| * ‖U (emb b n H)-emb b n K‖ := by
  obtain ⟨c,hc⟩ := h.compare b n
  exact le_of_tendsto_of_tendsto (hc _ _) ((hc H K).const_mul |t|)
    (Eventually.of_forall fun _ => Comparison.gap_exp _ hh hk t)

lemma on_herm {H : ChainOp d n} (hh : Hᴴ = H) (Y : ChainOp d n) :
    ‖U (emb b n H)-emb b n (Kpz.TraceState.hermPart Y)‖ ≤
      ‖U (emb b n H)-emb b n Y‖ := by
  have h₁ := h.on_adj b H Y
  rw [hh] at h₁
  rw [Kpz.TraceState.hermPart,emb_smul,emb_add,show ∀ x y z : Hs d,
      x - (1/2:ℂ) • (y+z) = (1/2:ℂ) • ((x-y)+(x-z)) from fun _ _ _ => by module,
    norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [h₁]
  linarith

end Realized


end Kpz.Fluctuation
