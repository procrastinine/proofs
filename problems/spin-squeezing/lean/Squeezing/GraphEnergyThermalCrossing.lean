module

public import Squeezing.GraphEnergyThermalEnergy
public import Squeezing.LayerTemperature

@[expose] public section

/-!
# Exact energy matching at finite volume

A charge-conserving Hamiltonian cannot have the polarized product as
a ground state under a positive macroscopic penalty at maximal charge.
The nonzero all-up coefficient forces a high level in its spectral support.
This gives a strict lower trial energy even without an estimate on the gap.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Thermal
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
open scoped InnerProductSpace

open QuarticThermal.Distance GraphDynamics Exchange
variable {N : ℕ} {ι : Type*} [Fintype ι]
  {H : Op N} {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

theorem extreme_overlap (b : OrthonormalBasis ι ℂ (Space N))
    {m : ι → ℝ} (hm : ∀ i, jz N (b i) = (m i:ℂ) • b i) :
    ∃ i, m i = (N:ℝ)/2 ∧ 0 < ‖inner ℂ (b i) (plusX N)‖^2 := by
  let x : Config N := fun _ => true
  let p := PiLp.projₗ (𝕜:=ℂ) 2 (fun _ : Config N => ℂ) x
  have hcard : (0:ℝ) < Fintype.card (Config N) := by exact_mod_cast Fintype.card_pos
  have he : p (plusX N) ≠ 0 := by
    change (((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ) ≠ 0
    exact_mod_cast (by positivity : (Real.sqrt (Fintype.card (Config N):ℝ))⁻¹ ≠ 0)
  rw [←b.sum_repr (plusX N),map_sum] at he
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [map_smul,b.repr_apply_apply,smul_eq_mul] at hi
  have ha := left_ne_zero_of_mul hi
  have hv : b i x ≠ 0 := right_ne_zero_of_mul hi
  have hx : (∑ k, z x k)*b i x = (m i:ℂ)*b i x := congrArg p (hm i)
  rw [ChainPhase.z_sum] at hx
  have hc : SpinBath.bathCharge x = N := by simp [SpinBath.bathCharge,x]
  rw [hc] at hx
  refine ⟨i,?_,sq_pos_of_pos (norm_pos_iff.mpr ha)⟩
  apply Complex.ofReal_injective
  push_cast
  exact (mul_right_cancel₀ hv hx).symm

theorem lower_level (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    (v : Space N) (hv : ‖v‖=1) (i : ι) (hi : expval H v < E i)
    (hp : 0 < ‖inner ℂ (b i) v‖^2) :
    ∃ j, E j < expval H v := by
  by_contra! hall
  have hl := Finset.sum_lt_sum (s:=Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_right (hall j) (sq_nonneg ‖inner ℂ (b j) v‖))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right hi hp⟩
  rw [←Finset.mul_sum,b.sum_sq_norm_inner_right,hv,one_pow,mul_one,
    ←Ward.diagonal_form H b E he] at hl
  exact lt_irrefl _ hl

theorem value_crossing (hs : H.toLinearMap.IsSymmetric) {e : ℝ}
    (hot : e < gibbs H H 0) (trial : ∃ g : Space N, ‖g‖ = 1 ∧ expval H g < e) :
    ∃! β, 0 < β ∧ gibbs H H β = e := by
  obtain ⟨g,hg,hl⟩ := trial
  let d := e - expval H g
  have hd : 0 < d := sub_pos.mpr hl
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  let t := ((N:ℝ)*Real.log 2+1)/d
  have ht : 0 < t := by unfold t; positivity
  have hc : gibbs H H t < e := by
    apply (energy_entropy H hs t ht g hg).trans_lt
    rw [←lt_sub_iff_add_lt',div_lt_iff₀ ht]
    change _ < d * (((N:ℝ)*Real.log 2+1)/d)
    rw [mul_div_cancel₀ _ hd.ne']
    linarith
  obtain ⟨b,E,he⟩ := eigenbasis H hs
  let : NeZero (2^N) := ⟨by positivity⟩
  have hfun : gibbs H H = fun s => avg (boltzmann E s) E := by
    funext s
    rw [gibbs_diagonal H H s b E he]
    simp_rw [level_expval _ _ _ (b.norm_eq_one _) (he _)]
    rfl
  have hx : gibbs H H t ≠ gibbs H H 0 := (hc.trans hot).ne
  rw [hfun] at hx
  obtain ⟨β,hβ,hmatch⟩ := intermediate_value_Ioo' ht.le (GibbsContinuity.energy H hs).continuousOn
    (show e ∈ Set.Ioo (gibbs H H t) (gibbs H H 0) from ⟨hc,hot⟩)
  refine ⟨β,⟨hβ.1,hmatch⟩,?_⟩
  intro γ hγ
  have heq := hγ.2.trans hmatch.symm
  rw [hfun] at heq
  exact (Layer.Thermal.law_strict E hx).injective heq

theorem crossing (hs : H.toLinearMap.IsSymmetric) (v : Space N)
    (hot : expval H v < gibbs H H 0) (trial : ∃ g : Space N, ‖g‖ = 1 ∧ expval H g < expval H v) :
    ∃! β, 0 < β ∧ gibbs H H β = expval H v :=
  value_crossing hs hot trial

namespace Control
variable {c C u R w : ℝ} (h : Control H c C u R w)
include h

theorem trial (hc : Commute H (jz N)) (hr : 2*R < u*((N:ℝ)-1)/4) :
    ∃ g : Space N, ‖g‖ = 1 ∧ expval H g < expval H (plusX N) := by
  have hd : Module.finrank ℂ (Space N)=2^N := by simp [Space,finrank_euclideanSpace,Config]
  obtain ⟨b,E,m,_,he,hm,_⟩ := Axial.triple_basis hd H (jz N) H h.symmetric
    (FieldGround.z_symmetric N) h.symmetric hc (Commute.refl _) hc.symm
  obtain ⟨i,hi,hp⟩ := extreme_overlap b hm
  have hq : expval ((jz N)^2) (b i) = ((N:ℝ)/2)^2 := by
    apply level_expval _ _ _ (b.norm_eq_one i)
    change jz N (jz N (b i)) = _
    rw [hm,map_smul,hm,smul_smul,hi,Complex.ofReal_pow,pow_two]
  have hl := h.lower _ (b.norm_eq_one i)
  have hn : (0:ℝ) < N := by exact_mod_cast h.size
  rw [level_expval _ _ _ (b.norm_eq_one i) (he i),hq,
    show u/(N:ℝ)*(N/2)^2 = u*N/4 by field_simp; ring] at hl
  have hu : expval H (plusX N) < E i := by
    linarith only [hl,hr,h.polarized,mul_nonneg h.positive.le (deficit_pos h.size (b i))]
  obtain ⟨j,hj⟩ := lower_level he _ (plusX_norm N) i hu hp
  exact ⟨b j,b.norm_eq_one j,(level_expval _ _ _ (b.norm_eq_one _) (he j)).trans_lt hj⟩

theorem matching (hc : Commute H (jz N)) (hr : 2*R < u*((N:ℝ)-1)/4)
    (hot : expval H (plusX N) < gibbs H H 0) :
    ∃! β, 0 < β ∧ gibbs H H β = expval H (plusX N) :=
  crossing h.symmetric _ hot (h.trial hc hr)

end Control

end Squeezing.GraphEnergy.Thermal
