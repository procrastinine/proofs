module

public import Squeezing.GraphCostProtocol
public import Squeezing.GraphCostReflection

@[expose] public section

/-!
# Equivalence of the pure and density-operator readouts

One definition uses the complex exponential of the Hamiltonian. The
other uses the real-linear Schrödinger generator. Restriction of scalars
preserves products and the exponential, so the two evolutions agree on
every vector and at every time.
-/

noncomputable section
namespace Squeezing.GraphCost

open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime GuardHilbert
open Filter
open scoped Topology InnerProductSpace

variable {N : ℕ} {H : Op N}

theorem propagator_eq (H : Op N) (t : ℝ) (v : Space N) :
    propagator H t v = Protection.schrodinger H t v := by
  let F : Op N →+* (Space N →L[ℝ] Space N) :=
    { toFun := fun A => A.restrictScalars ℝ
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Continuous F :=
    (ContinuousLinearMap.restrictScalarsL ℂ (Space N) (Space N) ℝ ℝ).continuous
  have hg : F ((-Complex.I*(t:ℂ)) • H) = t • Protection.generator H := by
    apply ContinuousLinearMap.ext
    intro u
    change (-Complex.I*(t:ℂ)) • H u = t • ((-Complex.I) • H u)
    rw [←smul_assoc,Complex.real_smul,mul_comm]
  change F (NormedSpace.exp ((-Complex.I*(t:ℂ)) • H)) v =
    NormedSpace.exp (t • Protection.generator H) v
  rw [NormedSpace.map_exp_of_mem_ball (𝕂:=ℝ) F hf _ (by
    rw [NormedSpace.expSeries_radius_eq_top,Metric.eball_top_eq_univ]
    exact Set.mem_univ _),hg]

theorem mean_eq (H : Op N) (t : ℝ) (A : Op N) :
    mean (quench H t) A = expval A (Protection.schrodinger H t (plusX N)) := by
  rw [mean,quench,projector_trace,propagator_eq]
  rfl

theorem witness (H : Op N) (t q : ℝ) :
    Witness (quench H t) q ↔
      squeezeWitness (Protection.schrodinger H t (plusX N)) q := by
  simp only [Witness,Mixed.noise,mean_eq,squeezeWitness,GuardHilbert.variance]
  rfl

theorem magnetization_eq (H : Op N) (t : ℝ) :
    magnetization (quench H t) = 2/(N:ℝ)*expval (jx N) (Protection.schrodinger H t (plusX N)) :=
  by rw [magnetization,mean_eq]

variable {n : ℕ → ℕ} {A : ∀ k, Op (n k + 2)} {a : ℝ} {R : ℕ → ℝ}

theorem Family.power {κ : ℝ} (h : Family (n:=n) (fun k => quench (A k)) a R κ)
    (hR : Critical n R) {b : ℝ} (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k in atTop, squeezeWitness
      (Protection.schrodinger (A k) (b*scale (n k)) (plusX (n k+2)))
      (D/particles (n k)^(2/3:ℝ)) := by
  have h₁ := h.sequence (t:=fun k => b*scale (n k))
    (Eventually.of_forall fun k => (mul_pos hb (scale_positive _)).le)
  obtain ⟨B,hB,hu⟩ := h₁.upper (div_ne_zero (mul_ne_zero h.coupling hb.ne') (by norm_num))
    (cubic_time n a b)
  obtain ⟨C,hC,hc⟩ := hR
  refine ⟨B*(1+C^2),by positivity,?_⟩
  filter_upwards [hu,hc] with k hk hq
  apply (witness _ _ _).mp (hk.1.mono _)
  rw [←scale_square,le_div_iff₀' (sq_pos_of_pos (scale_positive _)),mul_left_comm,estimate_eq]
  gcongr

end Squeezing.GraphCost
