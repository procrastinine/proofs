import Kpz.ThermalCorrected.TransferScalar
import Kpz.ThermalCorrected.IntervalDensity
import Kpz.ThermalRegister.CutSplit
import Kpz.ThermalVertex.Equation
import Kpz.YangianCorrected.CellBound

/-!
# Averages separated at a closed edge

The register connects the two sides of a cut. When the edge at the cut is
closed, the sites on its right enter the average only through their
expectation, which is a multiple of the register spin. The sites on its left
enter only through one number, because the state that they prepare in the
register commutes with an irreducible spin.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]

/-- The operator acts trivially on the specified physical sites. -/
def Misses (P : Fin n → Prop) (Z : Joint α d n) : Prop := ∀ i, P i → (SU α i).Comm Z

/-- Supported in the register and the sites strictly before p. -/
abbrev Past (p : ℕ) (Z : Joint α d n) := Misses (fun i => p ≤ i.val) Z

/-- Supported in the register and the sites beginning at p. -/
abbrev Later (p : ℕ) (Z : Joint α d n) := Misses (fun i => i.val < p) Z

namespace Misses

variable {P Q : Fin n → Prop} {X Y Z : Joint α d n} {A : Obs d n}
omit [NeZero d]

lemma mono (h : Misses P Z) (hp : ∀ i, Q i → P i) : Misses Q Z := fun i hi => h i (hp i hi)

lemma one : Misses P (1 : Joint α d n) := fun i _ => (SU α i).comm_one

lemma zero : Misses P (0 : Joint α d n) :=
  fun _ _ _ _ => by rw [Matrix.zero_mul,Matrix.mul_zero]

lemma mul (hx : Misses P X) (hy : Misses P Y) : Misses P (X*Y) :=
  fun i hi => (SU α i).comm_mul (hx i hi) (hy i hi)

lemma add (hx : Misses P X) (hy : Misses P Y) : Misses P (X+Y) :=
  fun i hi => (SU α i).comm_add (hx i hi) (hy i hi)

lemma sub (hx : Misses P X) (hy : Misses P Y) : Misses P (X-Y) :=
  fun i hi => (SU α i).comm_sub (hx i hi) (hy i hi)

lemma smul (c : ℂ) (hx : Misses P X) : Misses P (c • X) :=
  fun i hi => (SU α i).comm_smul c (hx i hi)

lemma adjoint (hx : Misses P X) : Misses P Xᴴ := fun _ hi => adjoint_site (hx _ hi)

lemma aux (X : Matrix α α ℂ) : Misses P (auxHom α (Cfg d n) X) := fun _ _ _ _ =>
  (aux_site_comm _ _)

lemma site (h : Avoid P A) : Misses P (siteHom α (Cfg d n) A) := by
  intro i hi u v
  rw [SU_E,← map_mul,← map_mul]
  exact congrArg _ (h i hi u v)

lemma block (h : Misses P Z) (u v : α) : Avoid P (block u v Z) :=
  fun i hi p q => (commutes_site_blocks.mp
    (show Commute Z (siteHom α _ ((siteMU i).E p q)) from h i hi p q) u v).eq

lemma average (h : Misses P Z) : Avoid P (ptrA Z) := by
  rw [ptrA_blocks]
  exact Avoid.smul (Avoid.sum _ _ fun _ _ => h.block _ _) _

end Misses

variable {X Y Z : Joint α d n} {A E R : Obs d n}

lemma commute_past (hz : Past a Z) (ha : After a A) : Commute Z (siteHom α _ A) :=
  commutes_site_blocks.mpr fun u v => commute_separate (hz.block u v) ha

lemma commute_later (hz : Later a Z) (ha : Before a A) : Commute Z (siteHom α _ A) :=
  commutes_site_blocks.mpr fun u v => (commute_separate ha (hz.block u v)).symm

omit [NeZero d] in
lemma site_average (A : Obs d n) (Z : Joint α d n) :
    ntr (siteHom α _ A * Z) = ntr (A * ptrA Z) := by
  rw [← contract_ntr,contract_eq,Kpz.ThermalVertex.trace_right]

variable [Nonempty α]

lemma split_past (ha : After a A) (hz : Past a Z) :
    ntr (siteHom α _ A * Z) = ntr A * ntr Z := by
  have h (B : Obs d n) (hb : After a B) :
      ntr (siteHom α _ B * Z) = ntr B * ntr (ptrA Z) := by
    rw [site_average,(commute_separate hz.average hb).symm.eq,ntr_separate hz.average hb,mul_comm]
  have h₁ := h 1 Avoid.one
  rw [map_one,Matrix.one_mul,ntr_one,one_mul] at h₁
  rw [h A ha,h₁]

/-- A map that leaves the sites from a onwards untouched. -/
structure Passes (a : ℕ) (Λ : AddMonoid.End (Joint α d n)) : Prop where
  pull : ∀ {B : Obs d n}, After a B → ∀ Z, Λ (siteHom α _ B * Z) = siteHom α _ B * Λ Z
  keep : ∀ {Z}, Past a Z → Past a (Λ Z)

namespace Passes

variable {Λ Ω : AddMonoid.End (Joint α d n)}
omit [NeZero d] [Nonempty α]

lemma one : Passes a (1 : AddMonoid.End (Joint α d n)) := ⟨fun _ _ => rfl,fun h => h⟩

lemma mul (h : Passes a Λ) (h' : Passes a Ω) : Passes a (Λ*Ω) :=
  ⟨fun hb Z => (congrArg Λ (h'.pull hb Z)).trans (h.pull hb _),fun hz => h.keep (h'.keep hz)⟩

lemma sub (h : Passes a Λ) (h' : Passes a Ω) : Passes a (Λ-Ω) :=
  ⟨fun hb Z => by
    change Λ _ - Ω _ = _ * (Λ Z - Ω Z)
    rw [h.pull hb,h'.pull hb,Matrix.mul_sub],fun hz => (h.keep hz).sub (h'.keep hz)⟩

lemma linear (h : Passes a Λ) (c : ℂ) (Z : Joint α d n) : Λ (c • Z) = c • Λ Z := by
  have he := h.pull (B:=c • 1) (Avoid.one.smul c) Z
  rwa [map_smul,map_one,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.one_mul] at he

end Passes

omit [Nonempty α] in
lemma Passes.left (hx : Past a X) : Passes a (AddMonoidHom.mulLeft X) :=
  ⟨fun hb Z => by
    change X * _ = _ * (X * Z)
    rw [← Matrix.mul_assoc,(commute_past hx hb).eq,Matrix.mul_assoc],fun hz => hx.mul hz⟩

omit [NeZero d] [Nonempty α] in
lemma Passes.right (hx : Past a X) : Passes a (AddMonoidHom.mulRight X) :=
  ⟨fun _ _ => Matrix.mul_assoc _ _ _,fun hz => hz.mul hx⟩

omit [Nonempty α] in
lemma Passes.rotate {V : unitary (Joint α d n)} (hv : Past a (V : Joint α d n)) :
    Passes a (Kpz.Yangian.Corrected.CellWord.rotate _ V) := by
  have h : Past a (((V⁻¹ : unitary _) : Joint α d n)) := hv.adjoint
  have hm := (Passes.left hv).mul (Passes.right h)
  refine ⟨fun hb Z => ?_,fun hz => ?_⟩
  · have he := hm.pull hb Z
    change (V : Joint α d n) * ((_ * Z) * _) = _ * ((V : Joint α d n) * (Z * _)) at he
    change (V : Joint α d n) * _ * _ = _ * ((V : Joint α d n) * Z * _)
    simpa only [Matrix.mul_assoc] using! he
  · exact (hv.mul hz).mul h

/-- The sites beyond a closed edge act through their expectation. -/
theorem closed_right {Λ : AddMonoid.End (Joint α d n)} (hΛ : Passes a Λ)
    (he : Before a E) (hr : After a R) (hz : Later a Z) :
    ntr (siteHom α _ E * siteHom α _ R * Λ Z) =
      ntr (siteHom α _ E * Λ (auxHom α _ (contract R Z))) := by
  have hc : contract R Z = ∑ u, ∑ v, ntr (R * Kpz.ThermalTransport.Auxiliary.block u v Z) •
      Matrix.single u v (1:ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (contract R Z)]
    simp only [contract_apply,Matrix.smul_single,smul_eq_mul,mul_one]
  rw [hc]
  conv_lhs => rw [decompose Z]
  simp only [map_sum,Finset.mul_sum,ntr_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hb := hz.block u v
  rw [hΛ.pull hb,map_smul,hΛ.linear,Matrix.mul_smul,ntr_smul,← Matrix.mul_assoc,
    Matrix.mul_assoc (siteHom α _ E),← map_mul,← map_mul,
    (commute_separate he (hr.mul hb)).eq,map_mul,Matrix.mul_assoc]
  exact split_past (hr.mul hb) ((Misses.site he).mul (hΛ.keep (Misses.aux _)))

variable {s : ℕ} {X Z V E : Joint (SymIdx 2 s) d n} {Q : Cartesian (Obs d n)}

/-- An invariant density prepares a multiple of the identity in the register. -/
theorem prepared (hv : V * Vᴴ = 1) (hc : ∀ i, Commute V ((jointAux (Cfg d n) s + jointQ s Q) i))
    (hq : ∀ i, Commute E ((jointAux (Cfg d n) s + jointQ s Q) i))
    (B : Matrix (SymIdx 2 s) (SymIdx 2 s) ℂ) :
    ntr (E * (Vᴴ * auxHom _ _ B * V)) = ntr E * ntr B := by
  let K := jointAux (Cfg d n) s + jointQ s Q
  let M := V * E * Vᴴ
  have hv' : Vᴴ * V = 1 := mul_eq_one_comm.mp hv
  have hd (i) : Commute Vᴴ (K i) := by
    have h := (hc i).eq
    calc
      _ = Vᴴ * (K i * V) * Vᴴ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,hv,Matrix.mul_one]
      _ = Vᴴ * (V * K i) * Vᴴ := by rw [h]
      _ = _ := by rw [← Matrix.mul_assoc,hv',Matrix.one_mul]
  have hm (i) : Commute M (K i) := ((hc i).mul_left (hq i)).mul_left (hd i)
  obtain ⟨z,hz⟩ := spin_commutant (X:=contract 1 M) fun i => by
    have h := contract_ad (P:=(1:Obs d n)) M (spin s i) (Commute.one_left (Q i))
    have h₀ : adM (K i) M = 0 := by rw [ad_apply,(hm i).eq,sub_self]
    change contract 1 (adM (K i) M) = _ at h
    rw [h₀,map_zero,ad_apply] at h
    exact (sub_eq_zero.mp h.symm).symm
  have ht : ntr (contract (1:Obs d n) M) = ntr E := by
    rw [contract_eq,Kpz.ThermalVertex.trace_right,map_one,Matrix.one_mul,ntr_mul_comm,← Matrix.mul_assoc,hv',
      Matrix.one_mul]
  have hz' : z = ntr E := by
    rw [hz,ntr_smul,ntr_one,mul_one] at ht
    exact ht
  calc
    _ = ntr (siteHom _ _ (1:Obs d n) * (M * auxHom _ _ B)) := by
      rw [map_one,Matrix.one_mul,← Matrix.mul_assoc,ntr_mul_comm,← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
    _ = ntr (contract 1 M * B) := by rw [← contract_right,contract_eq,Kpz.ThermalVertex.trace_right]
    _ = _ := by rw [hz,hz',Matrix.smul_mul,Matrix.one_mul,ntr_smul]

/-- The sites before a closed edge act through one number. -/
theorem closed_left (hv : V * Vᴴ = 1)
    (hc : ∀ i, Commute V ((jointAux (Cfg d n) s + jointQ s Q) i))
    (hq : ∀ i, Commute E ((jointAux (Cfg d n) s + jointQ s Q) i))
    (hp : Past a V) (he : Past a E) (hz : Later a Z) :
    ntr (E * (Vᴴ * Z * V)) = ntr E * ntr Z := by
  have h (B : Matrix (SymIdx 2 s) (SymIdx 2 s) ℂ) (A : Obs d n) (ha : After a A) :
      ntr (E * (Vᴴ * (siteHom _ _ A * auxHom _ _ B) * V)) =
        ntr E * ntr (siteHom _ _ A * auxHom _ _ B) := by
    have hw : E * (Vᴴ * (siteHom _ _ A * auxHom _ _ B) * V) =
        siteHom _ _ A * (E * (Vᴴ * auxHom _ _ B * V)) := by
      rw [← Matrix.mul_assoc Vᴴ,(commute_past hp.adjoint ha).eq]
      simp only [← Matrix.mul_assoc]
      rw [(commute_past he ha).eq]
    have hx : ntr (auxHom (SymIdx 2 s) (Cfg d n) B) = ntr B := by
      simpa only [ntr_one,one_mul,map_one,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
        using prepared (E:=(1:Joint (SymIdx 2 s) d n)) (V:=(1:Joint (SymIdx 2 s) d n)) (Q:=Q)
          (by rw [conjTranspose_one,Matrix.one_mul]) (fun _ => Commute.one_left _)
          (fun _ => Commute.one_left _) B
    rw [hw,split_past ha (he.mul ((hp.adjoint.mul (Misses.aux _)).mul hp)),
      prepared hv hc hq,split_past ha (Misses.aux _),hx]
    ring
  conv_lhs => rw [decompose Z]
  conv_rhs => rw [decompose Z]
  simp only [Finset.mul_sum,Finset.sum_mul,ntr_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h _ _ (hz.block u v)

end Kpz.ThermalTransport.FiniteRow.SpinMoment
