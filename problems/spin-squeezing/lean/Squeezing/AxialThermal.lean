module

public import Squeezing.Axial
public import Squeezing.AxialProfile

@[expose] public section

/-!
# Nonquadratic easy-plane energies

An extra potential can reduce the outward Gibbs weights separately on
each side of zero. In that case the same moment bound holds. A uniformly
bounded change of the potential costs an explicit factor controlled by
its oscillation.
-/

noncomputable section
namespace Squeezing.Axial

open ChainOperators Exchange HybridCasimir HybridQuench HybridGibbs Conjecture
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] {m E r : ι → ℝ}

/-- A residual log weight does not increase in the outward direction
along an allowed step. -/
def Inward (s : Steps m) (u : ι → ℝ) : Prop :=
  ∀ i j, s.p i j ≠ 0 → (2*m i+1)*(u j-u i) ≤ 0

/-- The weighted transfer inequality on a single edge. -/
theorem inward_test {b m u v : ℝ} (h : (2*m+1)*(v-u) ≤ 0) :
    Real.exp (v-b*(m+1)^2) * lowerTest b (m+1) ≤
      Real.exp (u-b*m^2) * upperTest b m := by
  have he : Real.exp (u-b*(m+1)^2) * lowerTest b (m+1) =
      Real.exp (u-b*m^2) * upperTest b m :=
    quadratic_transfer rfl (by ring)
  rw [←he]
  rcases lt_trichotomy (2*m+1) 0 with hm|hm|hm
  · have h' : u ≤ v := by nlinarith
    apply mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (by linarith))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  · simp only [lowerTest,show m+1-1/2 = 0 by linarith,zero_mul,mul_zero,le_refl]
  · have h' : v ≤ u := by nlinarith
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    exact mul_nonneg (by linarith) (Real.exp_pos _).le

theorem Inward.moment [Nonempty ι] {s : Steps m} {u : ι → ℝ} (h : Inward s u)
    (hm : ∀ i, m i = 0 ∨ 1/2 ≤ |m i|) (b : ℝ) (hb : 0 < b) :
    (∑ i, Real.exp (u i-b*m i^2)*m i^2)/(∑ i, Real.exp (u i-b*m i^2)) ≤
      1/(2*b) + 1/4 := by
  apply s.moment_bound b hb hm _ (fun _ => Real.exp_pos _)
  intro i j hij
  rw [s.step i j hij]
  exact inward_test (h i j hij)

theorem Entries.inward (d : Entries E m r) (F : ℝ → ℝ) (a β : ℝ) (hβ : 0 < β)
    (hf : Confining F a) :
    Inward d.normalize (fun i => -β*(E i+F (m i)) + (β*a)*m i^2) := by
  intro i j hij
  dsimp only
  rw [d.conserved i j hij,d.normalize.step i j hij]
  linear_combination β*hf (m i)

theorem Entries.confining_moment [Nonempty ι] (d : Entries E m r) (F : ℝ → ℝ)
    (a β : ℝ) (ha : 0 < a) (hβ : 0 < β) (hf : Confining F a) :
    (∑ i, Real.exp (-β*(E i+F (m i)))*m i^2)/(∑ i, Real.exp (-β*(E i+F (m i)))) ≤
      1/(2*(β*a)) + 1/4 := by
  have h := (d.inward F a β hβ hf).moment d.charge_gap _ (mul_pos hβ ha)
  simpa only [add_sub_cancel_right] using h

/-- Comparison of normalized positive expectations when every unnormalized
weight increases by at most the same factor. -/
theorem mean_compare [Nonempty ι] (U V g : ι → ℝ) (c : ℝ)
    (hU : ∀ i, 0 < U i) (hV : ∀ i, 0 < V i) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i, V i ≤ U i ∧ U i ≤ c*V i) :
    (∑ i, U i*g i)/(∑ i, U i) ≤ c*((∑ i, V i*g i)/(∑ i, V i)) := by
  have hv : 0 < ∑ i, V i := Finset.sum_pos (fun i _ => hV i) Finset.univ_nonempty
  have h₁ : (∑ i, V i) ≤ ∑ i, U i := Finset.sum_le_sum fun i _ => (h i).1
  have h₂ : (∑ i, U i*g i) ≤ c*(∑ i, V i*g i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i).2 (hg i)
  rw [←mul_div_assoc]
  exact (div_le_div_of_nonneg_left (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hU i).le (hg i))) hv h₁).trans (div_le_div_of_nonneg_right h₂ hv.le)

variable {N : ℕ}

/-- The same joint basis diagonalizes every axial perturbation of $K$. -/
theorem profile_eigenbasis {K : Op N} (B : OrthonormalBasis ι ℂ (Space N))
    (E m : ι → ℝ) (hE : ∀ i, K (B i) = (E i:ℂ) • B i)
    (hm : ∀ i, jz N (B i) = (m i:ℂ) • B i) (F : ℝ → ℝ) (i : ι) :
    (K + profile N F) (B i) = ((E i+F (m i):ℝ):ℂ) • B i := by
  change K (B i) + profile N F (B i) = _
  rw [hE,profile_eigen F (hm i),Complex.ofReal_add,add_smul]

theorem square_gibbs {K : Op N} (B : OrthonormalBasis ι ℂ (Space N))
    (E m : ι → ℝ) (hE : ∀ i, K (B i) = (E i:ℂ) • B i)
    (hm : ∀ i, jz N (B i) = (m i:ℂ) • B i) (F : ℝ → ℝ) (β : ℝ) :
    gibbs (K + profile N F) ((jz N)^2) β =
      (∑ i, Real.exp (-β*(E i+F (m i)))*m i^2)/(∑ i, Real.exp (-β*(E i+F (m i)))) := by
  have hq (i : ι) : GuardHilbert.expval ((jz N)^2) (B i) = m i ^ 2 := by
    apply level_expval _ _ _ (B.norm_eq_one i)
    change jz N (jz N (B i)) = _
    rw [hm,map_smul,hm,smul_smul,Complex.ofReal_pow,pow_two]
  rw [gibbs_diagonal _ _ β B (fun i => E i+F (m i)) (profile_eigenbasis B E m hE hm F)]
  simp_rw [hq]

theorem profile_gibbs {K : Op N} (B : OrthonormalBasis ι ℂ (Space N))
    (E m : ι → ℝ) (hE : ∀ i, K (B i) = (E i:ℂ) • B i)
    (hm : ∀ i, jz N (B i) = (m i:ℂ) • B i) (F G : ℝ → ℝ) (β : ℝ) :
    gibbs (K + profile N F) (profile N G) β =
      (∑ i, Real.exp (-β*(E i+F (m i)))*G (m i))/(∑ i, Real.exp (-β*(E i+F (m i)))) := by
  have hq (i : ι) : GuardHilbert.expval (profile N G) (B i) = G (m i) :=
    level_expval _ _ _ (B.norm_eq_one i) (profile_eigen G (hm i))
  rw [gibbs_diagonal _ _ β B (fun i => E i+F (m i)) (profile_eigenbasis B E m hE hm F)]
  simp_rw [hq]

/-- A confining profile bounds the second moment even in the presence
of an arbitrary isotropic Hamiltonian. -/
theorem confining_bound (K : Op N) (hk : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hy : Commute K (transverse N 1 0))
    (hz : Commute K (jz N)) (F : ℝ → ℝ) (a β : ℝ)
    (ha : 0 < a) (hβ : 0 < β) (hf : Confining F a) :
    gibbs (K + profile N F) ((jz N)^2) β ≤ 1/(2*(β*a)) + 1/4 := by
  have hd : Module.finrank ℂ (Space N) = 2^N := by simp [Space,finrank_euclideanSpace,Config]
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨B,E,m,r,hE,hm,_,⟨d⟩⟩ := (spin_ladder N).spectrum hd hk hz
    (hx.add_right (commute_scalar hy.symm _).symm)
  rw [square_gibbs B E m hE hm F β]
  exact d.confining_moment F a β ha hβ hf

/-- If the potential is below a confining profile by at most $C$, the
second moment increases by a factor of at most $\exp(\beta C)$. -/
theorem perturbed_bound (K : Op N) (hk : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hy : Commute K (transverse N 1 0))
    (hz : Commute K (jz N)) (F G : ℝ → ℝ) (a β C : ℝ)
    (ha : 0 < a) (hβ : 0 < β) (hg : Confining G a)
    (hfg : ∀ t, F t ≤ G t ∧ G t ≤ F t + C) :
    gibbs (K + profile N F) ((jz N)^2) β ≤ Real.exp (β*C) * (1/(2*(β*a)) + 1/4) := by
  have hd : Module.finrank ℂ (Space N) = 2^N := by simp [Space,finrank_euclideanSpace,Config]
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨B,E,m,r,hE,hm,_,⟨d⟩⟩ := (spin_ladder N).spectrum hd hk hz
    (hx.add_right (commute_scalar hy.symm _).symm)
  rw [square_gibbs B E m hE hm F β]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (d.confining_moment G a β ha hβ hg) (Real.exp_pos _).le)
  apply mean_compare _ _ _ _ (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (fun _ => sq_nonneg _)
  intro i
  obtain ⟨h₁,h₂⟩ := hfg (m i)
  rw [←Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by nlinarith),Real.exp_le_exp.mpr (by nlinarith)⟩

end Squeezing.Axial
