module

public import Squeezing.FieldGroundMixing

@[expose] public section

/-!
# Nonnegative interlayer correlations in a reflected ground vector

A Schmidt decomposition of a ground vector can be reflected into a
ground vector whose two sets of Schmidt vectors are identical. Products
of corresponding planar observables then have nonnegative expectation.
This allows order in each layer to yield order of the total spin even
if the ground space is degenerate.
-/

noncomputable section
namespace Squeezing.FieldGround.Layers
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinTraces OAT Parity
  HybridCasimir CollectiveTraces
open scoped InnerProductSpace

variable {n : ℕ} {ι : Type*} [Fintype ι] {E : ℝ} {v : Space (n+n)}

theorem selfcopy {H : Op (n+n)} {J t : ι → ℝ}
    (b : Halves.Interface (halves n) H (jz (n+n)) J t) (g : Ground H E v) :
    ∃ (s : Fin (Module.finrank ℂ (Space n)) → ℝ)
      (x : Fin (Module.finrank ℂ (Space n)) → Space n),
      (∀ i, 0 ≤ s i) ∧ Ground H E ((halves n).packet s x x) := by
  obtain ⟨s,x,y,hs,hx,hy,hv⟩ := (halves n).schmidt v
  have h := b.packet_bound hs hx hy 0
  have h₀ : field H (jz (n+n)) 0 = H := by simp [field]
  rw [←hv,h₀,g.mean] at h
  have hn : ∑ i, (s i)^2 = 1 := by
    rw [←(halves n).packet_norm hx hy,←hv,g.unit,one_pow]
  have hu : ‖(halves n).packet s x x‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [(halves n).packet_norm hx hx,hn,one_pow]
  have h₁ := g.minimum ((halves n).packet s x x)
  have h₂ := g.minimum ((halves n).packet s y y)
  rw [(halves n).packet_norm hx hx,hn,mul_one] at h₁
  rw [(halves n).packet_norm hy hy,hn,mul_one] at h₂
  exact ⟨s,x,hs,ground_of_minimum g.symmetric g.minimum hu (by linarith only [h,h₁,h₂])⟩

theorem paired_element {A : Single}
    (hr : ∀ (i : Fin n) (u v : Space n),
      localOp A (second i) ((halves n).pair u v) = (halves n).pair u (localOp A i v))
    (x u : Space n) :
    0 ≤ (inner ℂ ((halves n).pair x x)
      ((layerSum (n:=n) first A * layerSum (n:=n) second A) ((halves n).pair u u))).re := by
  have h : inner ℂ ((halves n).pair x x)
      ((layerSum (n:=n) first A * layerSum (n:=n) second A) ((halves n).pair u u)) =
      (∑ i : Fin n, inner ℂ x (localOp A i u)) *
        star (∑ i : Fin n, inner ℂ x (localOp A i u)) := by
    simp only [layerSum,mul_apply_eq_comp,sum_apply,map_sum,hr,left_site,inner_sum,
      Halves.product,star_sum,Complex.star_def,inner_conj_symm]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem paired_nonneg {A : Single}
    (hr : ∀ (i : Fin n) (u v : Space n),
      localOp A (second i) ((halves n).pair u v) = (halves n).pair u (localOp A i v))
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (x : ι → Space n) :
    0 ≤ expval (layerSum (n:=n) first A * layerSum (n:=n) second A) ((halves n).packet s x x) := by
  rw [expval,(halves n).packet_element]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hs i) (hs j)) (paired_element hr (x i) (x j))

theorem paired_order {A : Single} (hA : Pauli A)
    (hr : ∀ (i : Fin n) (u v : Space n),
      localOp A (second i) ((halves n).pair u v) = (halves n).pair u (localOp A i v))
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (x : ι → Space n) :
    let ψ := (halves n).packet s x x
    ‖layerSum first A ψ‖^2 + ‖layerSum second A ψ‖^2 ≤ 4*‖halfSpin (n+n) A ψ‖^2 := by
  let ψ := (halves n).packet s x x
  have h₁ := paired_nonneg hr hs x
  have h₂ : inner ℂ (layerSum first A ψ) (layerSum second A ψ) =
      inner ℂ ψ ((layerSum (n:=n) first A * layerSum (n:=n) second A) ψ) := by
    rw [mul_apply_eq_comp]
    unfold layerSum
    rw [sum_apply,sum_inner,sum_apply Finset.univ (fun i : Fin n => localOp A (first i)),inner_sum]
    exact Finset.sum_congr rfl fun i _ => (hA (first i)).1 _ _
  have h₃ : ‖halfSpin (n+n) A ψ‖^2 =
      1/4 * ‖layerSum first A ψ + layerSum second A ψ‖^2 := by
    rw [halfSpin,sumLocal,sum_halves,smul_apply,norm_smul,mul_pow,add_apply]
    unfold layerSum
    norm_num
  change ‖layerSum first A ψ‖^2 + ‖layerSum second A ψ‖^2 ≤ 4*‖halfSpin (n+n) A ψ‖^2
  rw [h₃,norm_add_sq (𝕜:=ℂ),h₂]
  change 0 ≤ (inner ℂ ψ ((layerSum (n:=n) first A * layerSum (n:=n) second A) ψ)).re at h₁
  linarith! only [h₁]

end Squeezing.FieldGround.Layers
