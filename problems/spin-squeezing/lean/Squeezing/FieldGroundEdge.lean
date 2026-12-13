module

public import Squeezing.FieldGroundCollective

@[expose] public section

/-!
# Exact field and quench reductions without rotational symmetry

Suppose K preserves the charge and has the aligned product as a ground
vector. After adding any potential F(Q) and a nonnegative transverse
field, every ground vector remains a ground vector of K and minimizes
F(Q) − hX as well. Under a free quench the same potential determines
all spin readouts from the aligned product.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinBath ChargeWave Axial
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N} {F : ℝ → ℝ} {h E e : ℝ} {ψ : Space N}

theorem edge_ground (hc : Commute K (jz N)) (hk : Ground K E (plusX N)) (hh : 0 ≤ h)
    (g : Ground (field (K+profile N F) (jx N) h) e ψ) :
    Ground K E ψ ∧ Ground (field (profile N F) (jx N) h) (e-E) ψ := by
  obtain ⟨r,v,hv⟩ := field_ground_exists (profile_symmetric N F) h
  obtain ⟨u,hu,he⟩ := profile_ground_state hh hv
  have hu₀ := aligned_state_eigen hc hk.eigen u
  have hh₀ : field (K+profile N F) (jx N) h = K + field (profile N F) (jx N) h :=
    by rw [field,field,add_sub_assoc]
  rw [hh₀] at g
  have hh₁ : (K + field (profile N F) (jx N) h) (state N u) =
      ((E+r:ℝ):ℂ) • state N u := by
    rw [add_apply,he,hu₀,Complex.ofReal_add,add_smul]
  have ht := g.minimum (state N u)
  rw [expval,hh₁,inner_smul_right,Complex.re_ofReal_mul,norm_square] at ht
  have htop := (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hu))).mp ht
  have h₁ := hk.minimum ψ
  have h₂ := hv.minimum ψ
  rw [g.unit,one_pow,mul_one] at h₁ h₂
  have h₃ := g.mean
  rw [QuarticThermal.form_add] at h₃
  have h₄ : e-E = r := by linarith only [h₁,h₂,h₃,htop]
  rw [h₄]
  exact ⟨ground_of_minimum hk.symmetric hk.minimum g.unit (by linarith only [h₁,h₂,h₃,htop]),
    ground_of_minimum hv.symmetric hv.minimum g.unit (by linarith only [h₁,h₂,h₃,htop])⟩

theorem edge_quench (hc : Commute K (jz N))
    (he : K (plusX N) = (E:ℂ) • plusX N) (F : ℝ → ℝ) (t q : ℝ) :
    squeezeWitness (Protection.schrodinger (K + profile N F) t (plusX N)) q ↔
      squeezeWitness (Protection.schrodinger (profile N F) t (plusX N)) q := by
  rw [evolution]
  exact initial_test (hc.add_left (profile_charge _ _)) (e:=E) (by rw [add_apply,he]) _ _

/-- For a quadratic potential the entire finite-volume field analysis can
therefore be applied to the collective Hamiltonian alone. -/
theorem edge_quadratic {a : ℝ} (hc : Commute K (jz N))
    (hk : Ground K E (plusX N)) (hh : 0 ≤ h)
    (g : Ground (field (ChargeTorque.system K a) (jx N) h) e ψ) :
    Ground (field (ChargeTorque.system (0 : Op N) a) (jx N) h) (e-E) ψ := by
  rw [ChargeTorque.system,←profile_quadratic] at g
  rw [ChargeTorque.system,zero_add,←profile_quadratic]
  exact (edge_ground hc hk hh g).2

end Squeezing.FieldGround
