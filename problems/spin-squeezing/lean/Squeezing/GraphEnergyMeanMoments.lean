module

public import Squeezing.GraphEnergyMeanProduct
public import Squeezing.GraphEnergyMeanPhase
public import Squeezing.GraphDynamicsXXZ

@[expose] public section

/-!
# Pair means and energy of the uniform polarized product

On a hollow stochastic graph, polarization p gives energy per spin
−J p²/8 for every volume, independently of the longitudinal coupling.
Choosing p=2m at the scalar maximizer supplies the exact pressure trial.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Exchange HybridProduct ThermalTail FieldGround.Layers SignedReadout ThermalQuench
  GraphDynamics GibbsSymmetry Layer.Thermal
variable {N : ℕ} {i j : Fin N} {P : Mat N} {A : Single} {c u m : ℝ}

theorem x_ket (b : Config N) (i : Fin N) :
    localOp X i (ket b) = (sgn (b i):ℂ) • ket b := by
  rw [x_flip_site,flip_eigen]

theorem x_commutes (p : ℝ) (i : Fin N) :
    Commute (localOp X i) (Mixed.state N p 0) := by
  obtain ⟨b,hb⟩ := ket_basis N
  apply Velocity.on_basis b
  intro k
  rw [hb,mul_apply_eq_comp,mul_apply_eq_comp,state_ket,x_ket,map_smul,map_smul,
    state_ket,x_ket,smul_comm]

theorem product_xx (p : ℝ) (h : i ≠ j) :
    mean (Mixed.state N p 0) (localOp X i * localOp X j) = p^2 := by
  have he (b : Config N) : expval (localOp X i*localOp X j) (twisted b 0) =
      sgn (b i) * sgn (b j) := by
    rw [twisted_initial]
    apply level_expval _ _ _ (ket_norm b)
    rw [mul_apply_eq_comp,x_ket,map_smul,x_ket,smul_smul,Complex.ofReal_mul,mul_comm]
  simp only [Mixed.state,mixture_mean,he,law_pair p i j h]

theorem product_perp (p : ℝ) (h : i ≠ j) (ha : A = Y ∨ A = Z) :
    mean (Mixed.state N p 0) (localOp A i * localOp A j) = 0 := by
  have hh : localOp A i * localOp X i = -(localOp X i * localOp A i) := by
    rcases ha with rfl|rfl
    · exact xy_anti i
    rw [zx_anti i,neg_neg]
  rw [mean,cyclic,mul_assoc,trace_anti (x_axis.square i) hh
    ((site_commute _ _ i j h).mul_right (x_commutes p i)),Complex.zero_re]

theorem component_product (h : Regular P c) (p r : ℝ) (A : Single)
    (ha : ∀ i j : Fin N, i ≠ j →
      mean (Mixed.state N p 0) (localOp A i * localOp A j) = r) :
    mean (Mixed.state N p 0) (component A P) = N*r/4 := by
  let ρ := Mixed.state N p 0
  have hh (i j) : mean ρ ((P i j:ℂ) • (site A i * site A j)) = P i j * (r/4) := by
    rw [mean_scale,site,site,scalar_mul,mul_scalar,show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast; rfl,
      mean_scale,mean_scale]
    by_cases he : i=j
    · subst j
      rw [h.hollow,zero_mul,zero_mul]
    unfold ρ
    rw [ha i j he]
    ring
  change mean ρ (component A P) = _
  simp only [component,mean_sum,hh,←Finset.sum_mul,h.rows,one_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem product_V (h : Regular P c) (p u v : ℝ) :
    mean (Mixed.state N p 0) (V (u • P) (u • P) (v • P)) = N*u*p^2/4 := by
  rw [V,mean_add,mean_add,component_scale,component_scale,component_scale,
    mean_scale,mean_scale,mean_scale,component_product h p (p^2) X (fun _ _ => product_xx p),
    component_product h p 0 Y (fun _ _ hij => product_perp p hij (Or.inl rfl)),
    component_product h p 0 Z (fun _ _ hij => product_perp p hij (Or.inr rfl))]
  ring

theorem product_energy (h : Regular P c) (p J Jz : ℝ) :
    mean (Mixed.state N p 0) (xxz 0 J Jz P) = -(N:ℝ)*J*p^2/8 := by
  rw [xxz,mean_sub,mean_zero,mean_scale,product_V h]
  ring

theorem Phase.product_trial (h : Phase u m) (hp : Regular P c) (v : ℝ) :
    ∃ d : Density (Mixed.state N (2*m) 0),
      d.entropy + mean (Mixed.state N (2*m) 0) (V (u • P) (u • P) (v • P)) =
        N*pressure u m := by
  have hh (p : ℝ) (d : Density (Mixed.state N p 0))
      (hs : d.entropy = N*(Real.log (2*Real.cosh (u*m))-u*m*p)) (he : p=2*m) :
      d.entropy + mean (Mixed.state N p 0) (V (u • P) (u • P) (v • P)) =
        N*pressure u m := by
    rw [hs,product_V hp,he,pressure]
    ring
  have hd : Density (Mixed.state N (2*m) 0) := by
    rw [←h.fixed]
    exact (product_frame N (u*m)).density
  refine ⟨hd,hh _ hd ?_ rfl⟩
  have hs : ∀ p, p = Real.tanh (u*m) → ∀ d : Density (Mixed.state N p 0),
      d.entropy = N*(Real.log (2*Real.cosh (u*m))-u*m*p) := by
    rintro _ rfl d
    exact product_entropy N _
  exact hs _ h.fixed.symm hd

end Squeezing.GraphEnergy.MeanField
