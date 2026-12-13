module

public import Mbl.Heisenberg.Collar.Symmetry

/-!
# Exact identity on the strip

Embedding the isolated Hamiltonian leaves exactly two exchanges, one
at each end. Conjugating these separately and recombining the terms
gives the identity on all spins, including the two exterior sites.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

variable {c : Cut} {p : Base}

lemma sites_sum (hm : 1 ≤ c.m) {E : Type*} [AddCommMonoid E] (f : ℤ → E) :
    ∑ i ∈ c.sites, f i = f c.lastSite + ∑ i ∈ Ioo c.a c.lastSite, f i := by
  have he : c.sites = insert c.lastSite (Ioo c.a c.lastSite) := by
    ext i
    simp only [Cut.sites,Cut.lastSite,mem_Ioc,mem_insert,mem_Ioo]
    omega
  rw [he,sum_insert (by simp)]

lemma strip_sum (c : Cut) {E : Type*} [AddCommMonoid E] (f : ℤ → E) :
    ∑ i ∈ c.strip, f i = f c.a + (f (c.lastSite+1) + ∑ i ∈ c.sites, f i) := by
  have he : c.strip = insert c.a (insert (c.lastSite+1) c.sites) := by
    ext i
    simp only [Cut.strip,Cut.sites,Cut.lastSite,mem_Icc,mem_insert,mem_Ioc]
    omega
  rw [he,sum_insert,sum_insert] <;>
    simp only [Cut.sites,Cut.lastSite,mem_Ioc,mem_insert] <;> omega

lemma exchange_strip (hm : 1 ≤ c.m) (p : Base) (x : Point) :
    p.exchangePart c.strip x =
      embed c.sites_sub (p.exchangePart c.sites x) +
      p.coeff x c.a • exchange c.strip c.a +
      p.coeff x c.lastSite • exchange c.strip c.lastSite := by
  have he : c.lastSite+1 ∉ c.sites := by simp [Cut.sites,Cut.lastSite]
  have hb : c.lastSite+1+1 ∉ c.strip := by simp [Cut.strip,Cut.lastSite]
  rw [Base.exchangePart,Base.exchangePart,strip_sum,sites_sum hm,sites_sum hm,
    exchange_absent _ he,exchange_absent _ hb,smul_zero,smul_zero,zero_add,zero_add,map_sum]
  have h' : ∑ i ∈ Ioo c.a c.lastSite, p.coeff x i • exchange c.strip i =
      ∑ i ∈ Ioo c.a c.lastSite, embed c.sites_sub (p.coeff x i • exchange c.sites i) := by
    refine sum_congr rfl fun i hi => ?_
    have h₀ : i ∈ c.sites ∧ i+1 ∈ c.sites := by
      simp only [Cut.sites,Cut.lastSite,mem_Ioc,mem_Ioo] at hi ⊢
      omega
    rw [map_smul,embed_exchange c.sites_sub h₀.1 h₀.2]
  rw [h']
  abel

lemma physical_exchange (p : Base) (Λ : Finset ℤ) :
    p.exchangePart Λ (physical 0) = ((p.u^4096)⁻¹ : ℝ) • bonds Λ := by
  simp only [Base.exchangePart,Base.coeff,physical,mul_one,Complex.coe_smul,bonds,smul_sum]

lemma strip_model (hm : 1 ≤ c.m) (p : Base) :
    c.longitudinal p.ω + ((p.u^4096)⁻¹ : ℝ) • bonds c.strip =
    embed c.sites_sub (p.model c.sites (physical 0)) +
      p.coeff (physical 0) c.a • exchange c.strip c.a +
      p.coeff (physical 0) c.lastSite • exchange c.strip c.lastSite := by
  rw [← physical_exchange p,exchange_strip hm,Base.model_eq,bare_origin,map_add]
  unfold Cut.longitudinal fieldOp
  abel

theorem Valid.exact_identity (h : Valid p c.sites) (hm : 1 ≤ c.m) :
    coords (embed c.sites_sub (p.forward c.sites (physical 0)))
      (c.longitudinal p.ω + ((p.u^4096)⁻¹ : ℝ) • bonds c.strip) =
    c.longitudinal p.ω + embed c.west_sub (westPiece c p (physical 0)) +
      embed c.east_sub (eastPiece c p (physical 0)) + remainder c p (physical 0) := by
  have hx := h.toLarge.zero_allowed
  have hc := h.correction_eq hx real_origin
  rw [bare_origin] at hc
  rw [strip_model hm,coords_add,coords_add,coords_embed,
    ← h.boundary_eq hx real_origin,← h.boundary_eq hx real_origin,
    sub_eq_iff_eq_add.mp hc.symm,map_add]
  rw [add_assoc (c.longitudinal p.ω),add_assoc (c.longitudinal p.ω),
    recombine hm]
  unfold Cut.longitudinal fieldOp
  abel

end Mbl.Heisenberg.Collar
