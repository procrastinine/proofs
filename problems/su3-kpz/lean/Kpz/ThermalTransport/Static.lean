import Kpz.ThermalState.Embedding
import Kpz.ThermalTransport.Equilibrium

/-!
# Local Gibbs covariance in open intervals

We form the connected covariance before taking the large-volume limit.
Cyclicity of the finite Gibbs trace makes the commutator symmetric for
this covariance. Thus it descends to the quotient by vectors of zero
thermal norm, even without assuming faithfulness of the limiting state.
-/

noncomputable section

open Matrix Filter Kpz.ThermalState Kpz.Setting
open scoped Topology ComplexConjugate

namespace Kpz.ThermalTransport

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H A B : Matrix ι ι ℂ) (β : ℝ)

theorem gibbs_star (hH : Hᴴ = H) :
    conj (gibbs H β A) = gibbs H β Aᴴ := by
  rw [gibbs,gibbs,map_div₀,partition,← Complex.star_def,
    ← Matrix.trace_conjTranspose,← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul,weight_conjTranspose H _ hH,Matrix.trace_mul_comm]

/-- The sesquilinear connected pairing. -/
def covariance : ℂ := connected H β Aᴴ B

theorem covariance_conj (hH : Hᴴ = H) :
    conj (covariance H A B β) = covariance H B A β := by
  rw [covariance,covariance,connected,connected,map_sub,map_mul,
    gibbs_star H _ _ hH,gibbs_star H _ _ hH,gibbs_star H _ _ hH,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,mul_comm]

theorem covariance_add (D : Matrix ι ι ℂ) :
    covariance H (A+B) D β = covariance H A D β + covariance H B D β := by
  simp only [covariance,connected,Matrix.conjTranspose_add,gibbs_add,add_mul]
  ring

theorem covariance_smul (z : ℂ) :
    covariance H (z • A) B β = conj z * covariance H A B β := by
  simp only [covariance,connected,Matrix.conjTranspose_smul,Matrix.smul_mul,
    gibbs_smul,Complex.star_def]
  ring

theorem covariance_nonneg [Nonempty ι] (hH : Hᴴ = H) :
    0 ≤ (covariance H A A β).re := by
  have e : covariance H A A β =
      gibbs H β ((centered H β A)ᴴ * centered H β A) := by
    have hc : (centered H β A)ᴴ = centered H β Aᴴ := by
      rw [centered,centered,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one,Complex.star_def,gibbs_star H _ _ hH]
    rw [hc,gibbs_centered_mul,covariance,centered,connected,connected,
      Matrix.mul_sub, Matrix.mul_smul,Matrix.mul_one, gibbs_sub,gibbs_smul,
      gibbs_sub,gibbs_smul,gibbs_one H _ hH]
    ring
  rw [e,gibbs_norm_sq H _ _ hH]
  exact div_nonneg (sq_nonneg _) (partition_pos H β hH).le

/-- The commutator with an energy is symmetric for the covariance in every state whose own exponent `K` commutes with this
energy. -/
theorem covariance_commutator {K : Matrix ι ι ℂ} (hH : Hᴴ = H) (hc : Commute K H) :
    covariance K (H*A-A*H) B β = covariance K A (H*B-B*H) β := by
  rw [covariance,covariance,connected,connected, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,hH, Matrix.sub_mul,Matrix.mul_sub,
    gibbs_sub,gibbs_sub,gibbs_sub,gibbs_sub,gibbs_cycle K H Aᴴ β hc,
    gibbs_cycle K H B β hc, Matrix.mul_assoc H Aᴴ B,
    gibbs_cycle K H (Aᴴ*B) β hc, Matrix.mul_assoc, Matrix.mul_assoc]
  ring

end Finite

variable {d : ℕ} [NeZero d]

/-- Translation of an observable in the algebra of local spins. -/
def translate (x : ℤ) : Loc d →ₗ[ℂ] Loc d where
  toFun v := ⟨Sh x v,Sh_mem_Loc v.2 x⟩
  map_add' v w := by ext1; exact map_add _ _ _
  map_smul' z v := by ext1; exact map_smul _ _ _

/-- The matrix of a local observable in the interval of radius $n+1$
centered at $x$. For fixed support this is the usual embedded observable
once the interval contains the support. -/
def inBox (n : ℕ) (x : ℤ) (v : Loc d) :=
  toMat (x - ((n:ℤ)+1)) (edges n+1) (v : Hs d)

theorem inBox_translate (n : ℕ) (x y : ℤ) (v : Loc d) :
    inBox n (x+y) (translate y v) = inBox n x v := by
  change toMat (x+y-(n+1:ℤ)) (edges n+1) (Sh y (v : Hs d)) = _
  rw [show x+y-(n+1:ℤ) = x-(n+1:ℤ)+y by ring,toMat_Sh]
  rfl

theorem inBox_commutator (η : Bond d) (v : Loc d) :
    ∀ᶠ n : ℕ in atTop, inBox n 0 (η.Kloc v) =
      chainH η n * inBox n 0 v - inBox n 0 v * chainH η n := by
  obtain ⟨r,hr⟩ := v.2
  filter_upwards [eventually_ge_atTop r] with n hn
  have e : η.HZ (0-(n+1:ℤ)) (edges n+1) = chainH η n := by
    simpa only [zero_add,chainH] using η.HZ_shift 0 (0-(n+1:ℤ)) (edges n+1)
  unfold inBox
  rw [η.Kloc_coe,η.Kfun_eq hr (b := 0-(n+1:ℤ)) (L := edges n+1) (by omega)
    (by unfold edges; push_cast; omega),η.KΛ_eq_emb,toMat_emb,e]

/-- Radius of a local support in the tracial basis. This uses the
tracial norm only to express a bound on coefficients of finite matrices. -/
def Supported (v : Loc d) (r : ℕ) : Prop :=
  (v : Hs d) ∈ HL (Iv (-(r:ℤ)) (2*r+1))

/-- Static inputs at a fixed finite temperature. The same limit is
obtained from intervals about any fixed center. Exponential clustering
is expressed in normalized Hilbert-Schmidt norms, allowing exponential
growth in the support lengths as in the elementary conversion from
operator norm. There is no time evolution in these hypotheses. The state can
contain a conserved field `f` on all sites, which is absent by default. The
interaction `η` alone generates the dynamics. -/
structure GibbsLimit (η : Bond d) (β : ℝ) (f : Yangian.One d := 0) where
  conserved : η.Conserves f
  real : fᴴ = f
  Q : Loc d → Loc d → ℂ
  limit : ∀ v w : Loc d, ∀ x : ℤ, Tendsto (fun n : ℕ =>
    covariance (fieldEnergy η β f (edges n)) (inBox n x v) (inBox n x w) 1) atTop (𝓝 (Q v w))
  C : ℝ
  B : ℝ
  rate : ℝ
  coefficient : 1 ≤ C
  growth : 1 ≤ B
  decay : 0 < rate
  cluster : ∀ v w : Loc d, ∀ r s, Supported v r → Supported w s → ∀ m : ℤ,
    ‖Q v (translate m w)‖ ≤
      C^2 * B^(r+s) * ‖v‖ * ‖w‖ * Real.exp (-(rate * |(m:ℝ)|))

namespace GibbsLimit

variable {η : Bond d} {β : ℝ} {f : Yangian.One d} (G : GibbsLimit η β f)

/-- Without a field the covariance is a limit of covariances at the inverse temperature `β`. -/
theorem converges (G : GibbsLimit η β) (v w : Loc d) (x : ℤ) : Tendsto (fun n : ℕ =>
    covariance (chainH η n) (inBox n x v) (inBox n x w) β) atTop (𝓝 (G.Q v w)) := by
  have h := G.limit v w x
  simp only [covariance,fieldEnergy_zero,connected_scale] at h
  exact h

include G in
theorem field_herm (n : ℕ) : (fieldEnergy η β f n)ᴴ = fieldEnergy η β f n := fieldEnergy_herm η β G.real n

include G in
theorem field_commute (n : ℕ) : Commute (fieldEnergy η β f n) (η.HZ 0 (n+1)) := fieldEnergy_commute η β G.conserved n

theorem hermitian (v w : Loc d) : starRingEnd ℂ (G.Q v w) = G.Q w v := by
  apply tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp (G.limit v w 0))
  simpa only [Function.comp_def,covariance_conj _ _ _ _ (G.field_herm _)] using
    G.limit w v 0

theorem add (v w u : Loc d) : G.Q (v+w) u = G.Q v u + G.Q w u := by
  apply tendsto_nhds_unique (G.limit (v+w) u 0)
  simpa only [inBox,Submodule.coe_add,toMat_add,covariance_add] using
    (G.limit v u 0).add (G.limit w u 0)

theorem smul (z : ℂ) (v w : Loc d) :
    G.Q (z • v) w = starRingEnd ℂ z * G.Q v w := by
  apply tendsto_nhds_unique (G.limit (z • v) w 0)
  simpa only [inBox,Submodule.coe_smul_of_tower,toMat_smul,covariance_smul] using
    (G.limit v w 0).const_mul (starRingEnd ℂ z)

theorem nonneg (v : Loc d) : 0 ≤ (G.Q v v).re :=
  ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (G.limit v v 0))
    fun _ => covariance_nonneg _ _ _ (G.field_herm _)

theorem invariant (x : ℤ) (v w : Loc d) :
    G.Q (translate x v) (translate x w) = G.Q v w := by
  apply tendsto_nhds_unique (G.limit (translate x v) (translate x w) (0+x))
  simpa only [inBox_translate] using G.limit v w 0

theorem symmetric (v w : Loc d) : G.Q (η.Kloc v) w = G.Q v (η.Kloc w) := by
  apply tendsto_nhds_unique (G.limit (η.Kloc v) w 0)
  apply (G.limit v (η.Kloc w) 0).congr'
  filter_upwards [inBox_commutator η v,inBox_commutator η w] with n hv hw
  rw [hv,hw,covariance_commutator _ _ _ _ (chain_Hermitian _ _) (G.field_commute _)]

end GibbsLimit
end Kpz.ThermalTransport
