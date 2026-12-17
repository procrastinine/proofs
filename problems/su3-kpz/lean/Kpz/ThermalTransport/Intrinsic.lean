import Kpz.ThermalTransport.RowProduct

/-!
# Clustering in the thermal norm of a local vector

Centering on the free interval changes a representative by a scalar
only. Removing its bonds then converts the free norm to the tracial
one, with at most exponential growth in the support. Consequently
a correlation bound involving only physical Hilbert norms is available
as soon as the separation exceeds a constant times the support radii.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace

namespace Kpz.ThermalTransport
namespace Auxiliary

variable {d n : ℕ} [NeZero d] (η : Bond d) (β : ℝ)

private theorem remove_bonds (A : Obs d (n+1)) (S : Finset (Fin n)) :
    (gibbs 0 β (Aᴴ*A)).re ≤ (correctionBound η (β/2)^4)^S.card *
      (gibbs (bondEnergy η S) β (Aᴴ*A)).re := by
  induction S using Finset.induction_on with
  | empty => simp [bondEnergy]
  | @insert j S hj ih =>
    have h := cut_lower η β (insert j S) j A
    rw [Finset.erase_insert hj] at h
    rw [Finset.card_insert_of_notMem hj,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem nrmA_free (A : Obs d (n+1)) :
    nrmA A ≤ (correctionBound η (β/2)^2)^n * freeNorm η β A := by
  have ht : (gibbs 0 β (Aᴴ*A)).re = (trace (Aᴴ*A)).re / (d:ℝ)^(n+1) := by
    have he : weight (0 : Obs d (n+1)) β = 1 := by simp [weight]
    rw [gibbs,partition,he,Matrix.one_mul,trace_one,← Complex.ofReal_natCast,
      ← card_Cfg,Complex.div_ofReal_re]
  have h := remove_bonds η β A Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,← HZ_all,ht] at h
  unfold freeNorm nrmA
  rw [← Real.sqrt_sq (show 0 ≤ (correctionBound η (β/2)^2)^n by positivity),
    ← Real.sqrt_mul (sq_nonneg _),← pow_mul,Nat.mul_comm n 2,pow_mul,← pow_mul _ 2 2]
  exact Real.sqrt_le_sqrt h

end Auxiliary
namespace GibbsLimit
open Auxiliary

variable {d r s : ℕ} [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β)

theorem interior_scalar (m : ℕ) :
    G.interior m 1 = 0 := by
  apply norm_le_zero_iff.mp
  refine (G.interior_le 1).trans_eq ?_
  rw [deviation,centered_pair _ _ _ _ (η.HZ_conjTranspose _ _),centered,
    gibbs_one _ _ (η.HZ_conjTranspose _ _),one_smul,sub_self,
    Matrix.mul_zero,gibbs_zero_matrix,Complex.zero_re,Real.sqrt_zero,mul_zero]

theorem translated_interior {m : ℕ} (a : ℤ) (M : Obs d (m+1)) :
    G.form.T a (G.interior m M) = G.form.embed ⟨emb a (m+1) M,emb_mem_Loc _ _ _⟩ := by
  change G.form.T a (G.form.embed ⟨emb 0 (m+1) M,emb_mem_Loc _ _ _⟩) = _
  rw [G.form.T_embed]
  apply congrArg G.form.embed
  apply Subtype.ext
  change Sh a (emb 0 (m+1) M) = _
  rw [Sh_emb,zero_add]

theorem recenter {v : Loc d} (hv : Supported v r) :
    ∃ w : Loc d, Supported w r ∧ G.form.embed w = G.form.embed v ∧
      ‖w‖ ≤ (correctionBound η (β/2)^4)^(r+1) * ‖G.form.embed v‖ := by
  let M := toMat (-(r:ℤ)) (2*r+1) (v:Hs d)
  let A := centered (η.HZ 0 (2*r+1)) β M
  have hv' : G.form.T (-(r:ℤ)) (G.interior (2*r) M) = G.form.embed v := by
    rw [G.translated_interior]
    exact congrArg G.form.embed (Subtype.ext (emb_eq_of_mem hv))
  let w : Loc d := ⟨emb (-(r:ℤ)) (2*r+1) A,emb_mem_Loc _ _ _⟩
  refine ⟨w,emb_mem _ A,?_,?_⟩
  · change G.form.embed ⟨emb (-(r:ℤ)) (2*r+1) A,_⟩ = _
    rw [← G.translated_interior]
    unfold A
    rw [centered,map_sub,map_smul,G.interior_scalar,smul_zero,sub_zero,hv']
  · have he : freeNorm η β A = deviation (η.HZ 0 (2*r+1)) β M := by
      rw [deviation,centered_pair _ _ _ _ (η.HZ_conjTranspose _ _)]
      rfl
    change ‖emb (-(r:ℤ)) (2*r+1) A‖ ≤ _
    rw [norm_emb,← hv',LinearIsometry.norm_map]
    refine (nrmA_free η β A).trans ?_
    rw [he,pow_mul,show (correctionBound η (β/2)^2)^2 =
        correctionBound η (β/2)^4 by ring,pow_succ _ r,mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.deviation_le_interior M) (by positivity)

def localBase := G.B * correctionBound η (β/2)^4
def localCoefficient := G.C * correctionBound η (β/2)^4

theorem localBase_ge : 1 ≤ G.localBase :=
  one_le_mul_of_one_le_of_one_le G.growth (one_le_pow₀ (one_le_correctionBound _ _))

theorem localCoefficient_ge : 1 ≤ G.localCoefficient :=
  one_le_mul_of_one_le_of_one_le G.coefficient (one_le_pow₀ (one_le_correctionBound _ _))

theorem local_cluster {v w : Loc d} (hv : Supported v r) (hw : Supported w s) (m : ℤ) :
    ‖⟪G.form.embed v,G.form.T m (G.form.embed w)⟫_ℂ‖ ≤
      G.localCoefficient^2 * G.localBase^(r+s) * ‖G.form.embed v‖ * ‖G.form.embed w‖ *
        Real.exp (-(G.rate * |(m:ℝ)|)) := by
  obtain ⟨u,hu,hu',hu''⟩ := G.recenter hv
  obtain ⟨z,hz,hz',hz''⟩ := G.recenter hw
  conv_lhs => rw [← hu',← hz',G.form.T_embed,G.inner_embed]
  refine (G.cluster u z r s hu hz m).trans ?_
  have hb := zero_lt_one.trans_le G.growth
  calc
    _ ≤ G.C^2 * G.B^(r+s) * ((correctionBound η (β/2)^4)^(r+1) * ‖G.form.embed v‖) *
        ((correctionBound η (β/2)^4)^(s+1) * ‖G.form.embed w‖) *
          Real.exp (-(G.rate * |(m:ℝ)|)) := by gcongr
    _ = _ := by
      simp only [localCoefficient,localBase,pow_add,mul_pow]
      ring

end GibbsLimit
end Kpz.ThermalTransport
