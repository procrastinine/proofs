module

public import Squeezing.FieldGroundTransverse

@[expose] public section

/-!
# Extending a moment bound to degenerate ground states

An operator commuting with a conserved quantity preserves its spectral
subspaces. Consequently an estimate on the second moment in each such
subspace passes to arbitrary superpositions of ground states.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {H K Q : Op N} {e C : ℝ} {ψ : Space N}

theorem eigen_orthogonal (hK : K.toLinearMap.IsSymmetric) {x y : Space N}
    {r s : ℝ} (hr : K x = (r:ℂ) • x) (hs : K y = (s:ℂ) • y) (hne : r ≠ s) :
    inner ℂ x y = 0 := by
  have h : inner ℂ (K x) y = inner ℂ x (K y) := hK x y
  rw [hr, hs, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
  exact (mul_eq_zero.mp (show ((r:ℂ)-(s:ℂ)) * inner ℂ x y = 0 by rw [sub_mul,h,sub_self]))
    |>.resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))

theorem spectral_sum (hK : K.toLinearMap.IsSymmetric) (s : Finset ℝ)
    (v : ℝ → Space N) (he : ∀ r, K (v r) = (r:ℂ) • v r) :
    ‖∑ r ∈ s, v r‖^2 = ∑ r ∈ s, ‖v r‖^2 := by
  classical
  rw [← norm_square, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem r hr, norm_square]
  intro t _ ht
  exact eigen_orthogonal hK (he r) (he t) (Ne.symm ht)

theorem spectral_form (hK : K.toLinearMap.IsSymmetric) (s : Finset ℝ)
    (v : ℝ → Space N) (he : ∀ r, K (v r) = (r:ℂ) • v r)
    {X : Op N} (hc : Commute K X) :
    expval X (∑ r ∈ s, v r) = ∑ r ∈ s, expval X (v r) := by
  classical
  rw [expval, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [map_sum, inner_sum, Finset.sum_eq_single_of_mem r hr]
  · rfl
  intro t _ ht
  have h : K (X (v t)) = (t:ℂ) • X (v t) := by
    have hu : K (X (v t)) = X (K (v t)) := congrArg (fun A : Op N => A (v t)) hc.eq
    rw [hu, he, map_smul]
  exact eigen_orthogonal hK (he r) h (Ne.symm ht)

theorem sector_lift {D : ℝ} {X : Op N} (hK : K.toLinearMap.IsSymmetric)
    (hc : Commute K H) (hq : Commute K Q) (hx : Commute K X) (g : Ground H e ψ)
    (hs : ∀ (k : ℝ) (v : Space N), Ground H e v → K v = (k:ℂ) • v →
      ‖Q v‖^2 ≤ C + D*expval X v) :
    ‖Q ψ‖^2 ≤ C + D*expval X ψ := by
  classical
  have hn : Module.finrank ℂ (Space N)=2^N := by simp [Space, finrank_euclideanSpace, Exchange.Config]
  obtain ⟨b,r,t,_,hr,ht,_⟩ := Axial.triple_basis hn K H K hK g.symmetric hK hc (Commute.refl _)
    hc.symm
  let y := fun i => (b.repr ψ i) • b i
  let s := Finset.univ.image r
  let v := fun k => ∑ i ∈ Finset.univ.filter (fun i => r i = k), y i
  have hsv : ∑ k ∈ s, v k = ψ := by
    refine (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := r)
      (fun i hi => Finset.mem_image_of_mem r hi) y).trans ?_
    exact b.sum_repr ψ
  have hk (k : ℝ) : K (v k) = (k:ℂ) • v k := by
    unfold v
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show y i = _ from rfl, map_smul, hr, (Finset.mem_filter.mp hi).2, smul_comm]
  have he (k : ℝ) : H (v k) = (e:ℂ) • v k := by
    unfold v
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : t i = e
    · rw [show y i = _ from rfl, map_smul, ht, hi, smul_comm]
    have hz : b.repr ψ i = 0 := by
      rw [b.repr_apply_apply]
      exact eigen_orthogonal g.symmetric (ht i) g.eigen hi
    simp [y,hz]
  have hqk (k : ℝ) : K (Q (v k)) = (k:ℂ) • Q (v k) := by
    have ht' : K (Q (v k)) = Q (K (v k)) := congrArg (fun A : Op N => A (v k)) hq.eq
    rw [ht', hk, map_smul]
  have hbound (k : ℝ) : ‖Q (v k)‖^2 ≤ C*‖v k‖^2 + D*expval X (v k) := by
    by_cases hv : v k = 0
    · simp [hv, expval]
    have hp := norm_pos_iff.mpr hv
    let c := ((‖v k‖⁻¹:ℝ):ℂ)
    have hn' : ‖c‖ = ‖v k‖⁻¹ := by
      unfold c
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hu : ‖c • v k‖ = 1 := by
      rw [norm_smul, hn', inv_mul_cancel₀ hp.ne']
    have h := hs k (c • v k) ⟨g.symmetric, hu, by rw [map_smul, he, smul_comm], g.minimum⟩
      (by rw [map_smul, hk, smul_comm])
    rw [map_smul, norm_smul, complex_scaled_form, hn', mul_pow, inv_pow, inv_mul_eq_div,
      inv_mul_eq_div, ← mul_div_assoc, ← sub_le_iff_le_add, ←sub_div] at h
    have hh := (div_le_iff₀ (by positivity)).mp h
    linarith only [hh]
  have hu : ∑ k ∈ s, ‖v k‖^2 = 1 := by rw [← spectral_sum hK s v hk, hsv, g.unit, one_pow]
  rw [← hsv, map_sum, spectral_sum hK s (fun k => Q (v k)) hqk, spectral_form hK s v hk hx]
  refine (Finset.sum_le_sum (fun k _ => hbound k)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu, mul_one]

end Squeezing.FieldGround
