module

public import Squeezing.DiagonalPressureLine
public import Squeezing.WeightedTest

@[expose] public section

/-!
# A tilted comparison in an arbitrary orthonormal basis

In the basis in which the test is diagonal we minimize over diagonal
matrices only. Parseval's identity converts both terms in the quadratic
form to ordinary weighted sums of squares.
-/

noncomputable section
namespace Squeezing.DiagonalPressure
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity GibbsSymmetry
open scoped InnerProductSpace
variable {N : ℕ} {ρ σ A B D : Op N} {p q x s : ℝ}

variable {ι : Type*} [Fintype ι]
  (a : Frame ρ A) (b : Frame σ B) (e : OrthonormalBasis ι ℂ (Space N))

def element (D : Op N) (z : a.ι × b.ι) := ⟪b.basis z.2,D (a.basis z.1)⟫_ℂ

theorem mass (D : Op N) (x : ι → ℝ) (he : ∀ i, D (e i) = (x i : ℂ) • e i) :
    ∑ i, a.p i*‖D (a.basis i)‖^2 = ∑ k, expval ρ (e k)*(x k)^2 := by
  have hs : D = spectral e x := by
    apply on_basis e
    intro i
    rw [he,spectral_level]
  rw [hs]
  simp only [spectral_sq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Ward.diagonal_form ρ a.basis a.p a.eigen,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_inner_symm]
  ring

theorem row (D : Op N) (x : ι → ℝ) (he : ∀ i, D (e i) = (x i : ℂ) • e i) :
    ∑ z, a.p z.1*‖element a b D z‖^2 = ∑ k, expval ρ (e k)*(x k)^2 := by
  rw [Fintype.sum_prod_type,←mass a e D x he]
  simp only [element,←Finset.mul_sum,b.basis.sum_sq_norm_inner_right]

theorem col (D : Op N) (x : ι → ℝ) (he : ∀ i, D (e i) = (x i : ℂ) • e i) :
    ∑ z, b.p z.2*‖element a b D z‖^2 = ∑ k, expval σ (e k)*(x k)^2 := by
  have hs : D.toLinearMap.IsSymmetric := by
    rw [show D = spectral e x from on_basis e (fun i => (he i).trans (spectral_level e x i).symm)]
    exact fun v w => (spectral_move _ _ v w).symm
  rw [Fintype.sum_prod_type,Finset.sum_comm,←mass b e D x he]
  simp only [element,←Finset.mul_sum,WeightedTorque.switch a hs]

theorem restricted (x y : ι → ℝ) (hs : s ∈ Set.Ioc (0:ℝ) 1) :
    (∑ z, slope (a.p z.1) (b.p z.2) ‖element a b (spectral e x) z‖ s) ≤
      ∑ k, ((expval σ (e k)-expval ρ (e k))*(y k)^2 +
        expval ρ (e k)*(x k-y k)^2/s) := by
  have hm := Finset.sum_le_sum (s:=Finset.univ) fun z _ => slope_upper (a.pos z.1)
    (b.pos z.2) hs (element a b (spectral e x) z) (element a b (spectral e y) z)
  have hd : ∀ z, element a b (spectral e x) z - element a b (spectral e y) z =
      element a b (spectral e x-spectral e y) z := fun z => by
    rw [element,element,element,sub_apply,inner_sub_right]
  have he : ∀ i, (spectral e x-spectral e y) (e i) = ((x i-y i:ℝ):ℂ) • e i :=
    fun i => by rw [sub_apply,spectral_level,spectral_level,Complex.ofReal_sub,sub_smul]
  refine hm.trans_eq ?_
  simp only [hd,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,
    row a b e _ y (spectral_level e y),col a b e _ y (spectral_level e y),
    row a b e _ (fun i => x i-y i) he]

theorem pos (i : ι) (a : Frame ρ A) : 0 < expval ρ (e i) :=
  strict_level a.basis a.p a.pos a.eigen (e.norm_eq_one i)

theorem measured (x : ι → ℝ) :
    ∑ z, a.p z.1*‖element a b (spectral e x) z‖^2*
      (Real.log (b.p z.2)-Real.log (a.p z.1)) ≤
    ∑ k, expval ρ (e k)*(x k)^2*(Real.log (expval σ (e k))-Real.log (expval ρ (e k))) := by
  refine comparison (fun z : a.ι × b.ι => a.p z.1) (fun z => b.p z.2)
    (fun z => ‖element a b (spectral e x) z‖)
    (fun k => expval ρ (e k)) (fun k => expval σ (e k)) x
    (fun _ => a.pos _) (fun _ => b.pos _) (fun i => pos e i a) (fun i => pos e i b) ?_
  intro s hs
  refine (restricted a b e x (fun k =>
    target (expval ρ (e k)) (expval σ (e k)) (x k) s) hs).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => (slope_target (pos e i a) (pos e i b) hs _).symm

end Squeezing.DiagonalPressure
