module

public import Squeezing.HomogeneousRelative
public import Squeezing.GraphCostPure
public import Squeezing.AxialBasis

@[expose] public section

/-!
# From integer relations to operator-norm recurrence of quadratic twists

The energy and charge lists are simultaneous eigenvalues. They need
not be simple and no comparison between the multiplicities at different
energies is required. The operator-norm statement applies to the full
spin Hilbert space.
-/

noncomputable section
namespace Squeezing.Homogeneous

open ChainOperators Mixed Filter
open scoped Topology InnerProductSpace

variable {N : ℕ} {H A : Op N} {ι : Type*} [Fintype ι]
  {B : OrthonormalBasis ι ℂ (Space N)} {E q : ι → ℝ} {ε : ℝ}

def centeredSquare (N : ℕ) (q : ι → ℝ) (i : ι) := q i^2-(N:ℝ)/4

structure Joint (H : Op N) (B : OrthonormalBasis ι ℂ (Space N)) (E q : ι → ℝ) : Prop where
  energy : ∀ i, H (B i) = (E i:ℂ) • B i
  charge : ∀ i, jz N (B i) = (q i:ℂ) • B i

theorem joint_exists (hH : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N)) :
    ∃ (B : OrthonormalBasis (Fin (2^N)) ℂ (Space N)) (E q : Fin (2^N) → ℝ), Joint H B E q := by
  have hd : Module.finrank ℂ (Space N) = 2^N := by
    simp [Space,finrank_euclideanSpace,Exchange.Config]
  obtain ⟨b,e,m,_,he,hm,_⟩ := Axial.triple_basis hd H (jz N) (jz N)
    hH (GraphCost.axial_symmetric _) (GraphCost.axial_symmetric _) hc hc (Commute.refl _)
  exact ⟨b,e,m,he,hm⟩

def Twists (H : Op N) : Prop :=
  ∀ χ L ε : ℝ, 0 < ε → ∃ t w : ℝ, L < t ∧
    ‖propagator H t - phase w • twist N χ‖ < ε

def CenteredTwists (H : Op N) : Prop :=
  ∀ χ L ε : ℝ, 0 < ε → ∃ t : ℝ, L < t ∧
    ‖propagator H t - phase (χ*((N:ℝ)/4)) • twist N χ‖ < ε

theorem CenteredTwists.twists (h : CenteredTwists H) : Twists H := by
  intro χ L ε hε
  obtain ⟨t,ht,hh⟩ := h χ L ε hε
  exact ⟨t,_,ht,hh⟩

theorem diagonal_bound {f : ι → ℂ} (he : ∀ i, A (B i) = f i • B i) (hε : 0 < ε)
    (hf : ∀ i, ‖f i‖ < ε) : ‖A‖ < ε := by
  classical
  have hb : ∀ᶠ δ : ℝ in 𝓝 ε, 0 < δ ∧ ∀ i, ‖f i‖ ≤ δ :=
    (eventually_gt_nhds hε).and (eventually_all.mpr fun i =>
      (eventually_gt_nhds (hf i)).mono fun _ h => h.le)
  obtain ⟨δ,hδ,hp,hu⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[<] ε, δ < ε from self_mem_nhdsWithin).and
    (hb.filter_mono nhdsWithin_le_nhds)).exists
  have hc (i : ι) (v : Space N) : ⟪B i,A v⟫_ℂ = f i*⟪B i,v⟫_ℂ := by
    rw [←B.sum_repr v,map_sum,inner_sum,inner_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,he,inner_smul_right,inner_smul_right,inner_smul_right,B.inner_eq_ite]
    by_cases hij : i = j
    · subst j
      ring
    rw [ite_eq_right hij]
    ring
  apply lt_of_le_of_lt _ hδ
  refine ContinuousLinearMap.opNorm_le_bound _ hp.le fun v => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,←B.sum_sq_norm_inner_right,←B.sum_sq_norm_inner_right v,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hc,norm_mul,mul_pow]
  gcongr
  exact hu i

theorem level {v : Space N} {e : ℝ} (he : H v = (e:ℂ) • v) (t : ℝ) :
    propagator H t v = phase (-(t*e)) • v := by
  rw [propagator,phase]
  apply HybridGibbs.exp_eigen
  rw [smul_apply,he,smul_smul]
  congr 1
  push_cast
  ring

theorem square_level {v : Space N} {m : ℝ} (hm : jz N v = (m:ℂ) • v) (χ : ℝ) :
    twist N χ v = phase (-(χ*m^2)) • v := by
  apply level
  rw [sq,mul_apply_eq_comp,hm,map_smul,hm,smul_smul,Complex.ofReal_pow,sq]

namespace Joint

variable (h : Joint H B E q)
include h

theorem distance {t w χ : ℝ} (hε : 0 < ε)
    (hh : ∀ i, ‖phase (t*E i)-phase (w+χ*centeredSquare N q i)‖ < ε) :
    ‖propagator H t - phase (χ*((N:ℝ)/4)-w) • twist N χ‖ < ε := by
  apply diagonal_bound (B:=B) (f:=fun i => phase (-(t*E i))-
    phase (-(w+χ*centeredSquare N q i))) _ hε
  · intro i
    rw [phase_neg_shift]
    exact hh i
  intro i
  rw [sub_apply,level (h.energy i),smul_apply,square_level (h.charge i),smul_smul,
    ←phase_add,sub_smul]
  congr 3
  unfold centeredSquare
  ring

theorem twists (hs : RelativeSpans E (centeredSquare N q)) : Twists H := by
  intro χ L ε hε
  have hr := (hs.affine χ 0).recurs
  simp only [add_zero] at hr
  obtain ⟨t,w,ht,hx⟩ := hr L ε hε
  exact ⟨t,_,ht,h.distance hε hx⟩

theorem centered (hs : Spans E (centeredSquare N q)) : CenteredTwists H := by
  intro χ L ε hε
  obtain ⟨t,ht,hx⟩ := (hs.scale χ).recurs L ε hε
  refine ⟨t,ht,?_⟩
  simpa only [sub_zero] using h.distance (w:=0) (χ:=χ) (t:=t) hε
    (fun i => by simpa only [zero_add] using hx i)

theorem waiting {M : ℕ} {δ T : ℝ} (hgap : Gap M E (centeredSquare N q) δ)
    (hd : 0 < δ) (hε : 0 < ε) (hM : (1-ε^2/4)^M < 1/(2*count ι M))
    (hT : 8*count ι M ≤ T*δ) (χ : ℝ) :
    ∃ t ∈ Set.Ioo 0 T, ‖propagator H t - phase (χ*((N:ℝ)/4)) • twist N χ‖ < ε := by
  have hg : Gap M E (fun i => χ * centeredSquare N q i) δ := by
    intro n hn hx
    rw [dot_scale] at hx
    exact hgap n hn (right_ne_zero_of_mul hx)
  obtain ⟨t,ht,hx⟩ := quantitative hg hd hε hM hT
  refine ⟨t,ht,?_⟩
  simpa only [sub_zero] using h.distance (w:=0) (χ:=χ) (t:=t) hε
    (fun i => by simpa only [zero_add] using hx i)

end Joint

theorem twists_of_charge (hH : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N))
    (h : ∀ (B : OrthonormalBasis (Fin (2^N)) ℂ (Space N)) (E q : Fin (2^N) → ℝ),
      Joint H B E q → RelativeSpans E (centeredSquare N q)) : Twists H := by
  obtain ⟨B,E,q,hb⟩ := joint_exists hH hc
  exact hb.twists (h B E q hb)

end Squeezing.Homogeneous
