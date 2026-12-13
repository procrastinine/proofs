module

public import Squeezing.QuarticThermalSpectatorTensor

@[expose] public section

/-!
# Spectral statistics of independent exchange blocks

We keep the partition function of each block, its zero mean charge,
and a linear bound on its second charge moment. These data compose
when two exchange Hamiltonians act on disjoint groups of sites.
-/

noncomputable section
namespace Squeezing.Disordered

open ChainOperators Exchange HybridQuench QuarticThermal.Spectator
open scoped InnerProductSpace

variable {N a m : ℕ}

def weights {ι : Type*} (E : ι → ℝ) (β : ℝ) (i : ι) := Real.exp (-β*E i)

def Statistics (K : Op N) (Z : ℝ → ℝ) : Prop :=
  ∃ (B : OrthonormalBasis (Fin (2^N)) ℂ (Space N)) (E q : Fin (2^N) → ℝ),
    (∀ i, K (B i) = (E i : ℂ) • B i) ∧
    (∀ i, jz N (B i) = (q i : ℂ) • B i) ∧
    ∀ β : ℝ, (∑ i, weights E β i) = Z β ∧ (∑ i, weights E β i * q i) = 0 ∧
      (∑ i, weights E β i * q i^2) ≤ (N:ℝ)/3 * Z β

theorem charge_tensor (u : Space a) (v : Space m) :
    jz (a+m) (tensor u v) = tensor (jz a u) v + tensor u (jz m v) := by
  apply PiLp.ext
  intro x
  let y (i : Fin a) := x (Fin.castAdd m i)
  let z' (j : Fin m) := x (Fin.natAdd a j)
  change (∑ i,z x i) * (u y * v z') =
    ((∑ i,z y i) * u y) * v z' + u y * ((∑ j,z z' j) * v z')
  rw [Fin.sum_univ_add]
  change ((∑ i,z y i) + (∑ j,z z' j)) * (u y * v z') = _
  ring

private theorem sum_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ℝ) (g : κ → ℝ) :
    ∑ i : ι × κ, f i.1*g i.2 = (∑ i, f i)*(∑ j, g j) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem combine {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u x : ι → ℝ) (v y : κ → ℝ) (s t p q : ℝ)
    (hu : ∑ i,u i = s) (hv : ∑ j,v j = t)
    (hu' : ∑ i,u i*x i = 0) (hv' : ∑ j,v j*y j = 0)
    (hu'' : ∑ i,u i*x i^2 ≤ p*s) (hv'' : ∑ j,v j*y j^2 ≤ q*t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∑ i : ι × κ, u i.1*v i.2) = s*t ∧
    (∑ i : ι × κ, u i.1*v i.2*(x i.1+y i.2)) = 0 ∧
    (∑ i : ι × κ, u i.1*v i.2*(x i.1+y i.2)^2) ≤ (p+q)*(s*t) := by
  have h₁ (i : ι × κ) : u i.1*v i.2*(x i.1+y i.2) =
      (u i.1*x i.1)*v i.2 + u i.1*(v i.2*y i.2) := by ring
  have h₂ (i : ι × κ) : u i.1*v i.2*(x i.1+y i.2)^2 =
      (u i.1*x i.1^2)*v i.2 + u i.1*(v i.2*y i.2^2) +
        2*((u i.1*x i.1)*(v i.2*y i.2)) := by ring
  refine ⟨by rw [sum_product,hu,hv],?_,?_⟩
  · simp_rw [h₁,Finset.sum_add_distrib]
    rw [sum_product (fun i => u i*x i) v,sum_product u (fun j => v j*y j),
      hu',hv',zero_mul,mul_zero,zero_add]
  · simp_rw [h₂,Finset.sum_add_distrib]
    rw [←Finset.mul_sum,sum_product (fun i => u i*x i^2) v,sum_product u (fun j => v j*y j^2),
      sum_product (fun i => u i*x i) (fun j => v j*y j),hu',zero_mul,mul_zero,add_zero,hu,hv]
    linarith only [mul_le_mul_of_nonneg_right hu'' ht,mul_le_mul_of_nonneg_left hv'' hs]

theorem Statistics.join {K : Op a} {L : Op m} {H : Op (a+m)} {Z W : ℝ → ℝ}
    (hK : Statistics K Z) (hL : Statistics L W)
    (hH : ∀ u v, H (tensor u v) = tensor (K u) v + tensor u (L v)) :
    Statistics H (fun β => Z β * W β) := by
  obtain ⟨A,E,x,hE,hx,hA⟩ := hK
  obtain ⟨B,F,y,hF,hy,hB⟩ := hL
  obtain ⟨T,hT⟩ := tensor_basis A B
  let P := Fin (2^a) × Fin (2^m)
  let e : P ≃ Fin (2^(a+m)) := Fintype.equivOfCardEq (by simp [P,pow_add])
  let G (i : P) := E i.1 + F i.2
  let q (i : P) := x i.1 + y i.2
  have hs (u : Space a) (v : Space m) (c d : ℝ) :
      tensor ((c:ℂ) • u) v + tensor u ((d:ℂ) • v) = ((c+d:ℝ):ℂ) • tensor u v := by
    change onLeft v ((c:ℂ) • u) + onRight u ((d:ℂ) • v) = _
    rw [map_smul,map_smul,Complex.ofReal_add,add_smul]
    rfl
  refine ⟨T.reindex e,G ∘ e.symm,q ∘ e.symm,?_,?_,?_⟩
  · intro i
    rw [OrthonormalBasis.reindex_apply,hT,hH,hE,hF,hs]
    rfl
  · intro i
    rw [OrthonormalBasis.reindex_apply,hT,charge_tensor,hx,hy,hs]
    rfl
  · intro β
    obtain ⟨ha,ha',ha''⟩ := hA β
    obtain ⟨hb,hb',hb''⟩ := hB β
    have hp : 0 ≤ Z β := ha ▸ Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    have hr : 0 ≤ W β := hb ▸ Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    have hc (i : P) : weights G β i = weights E β i.1 * weights F β i.2 := by
      simp only [weights,G,mul_add,Real.exp_add]
    rw [←e.sum_comp (weights (G ∘ e.symm) β),
      ←e.sum_comp (fun i => weights (G ∘ e.symm) β i * (q ∘ e.symm) i),
      ←e.sum_comp (fun i => weights (G ∘ e.symm) β i * (q ∘ e.symm) i^2)]
    have hw (i : P) : weights (G ∘ e.symm) β (e i) = weights G β i := by
      simp only [weights,Function.comp_apply,e.symm_apply_apply]
    simp only [hw,hc,Function.comp_apply,e.symm_apply_apply,q,Nat.cast_add,add_div]
    exact combine (weights E β) x (weights F β) y _ _ _ _ ha hb ha' hb' ha'' hb'' hp hr

end Squeezing.Disordered
