import Kpz.ThermalCorrected.SignalChange
import Kpz.ThermalRegister.CutImagAverage
import Kpz.ThermalTransport.Realization

/-!
# Measuring a central current wave with boundary degrees of freedom

For a boundary interaction of finite width one may include the end
sites in the register. An embedding into the common matrix algebra
allows the incoming and outgoing rows to make this regrouping at
opposite ends.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Weighted Kpz.ThermalCurrent

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {q : One d} {k : ℝ} {H W : M ι}

def density (η : Bond d) (q : One d) : Two d :=
  (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).symm (η.jcur2 q)

lemma density_eq (η : Bond d) (q : One d) : toCfg (density η q) = η.jcur2 q :=
  (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).apply_symm_apply _

lemma density_star (η : Bond d) (hq : qᴴ = q) : (density η q)ᴴ = density η q := by
  apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
  change toCfg (density η q)ᴴ = toCfg (density η q)
  rw [← toCfg_conjTranspose,density_eq,η.jcur2_conjTranspose hq]

omit [Nonempty ι] [Nonempty κ] in
lemma evo_hom (f : M ι →ₐ[ℂ] M κ) (H X : M ι) (t : ℝ) :
    f (evo H t X) = evo (f H) t (f X) := by
  rw [← evo_imaginary,← evo_imaginary,imaginary_hom,map_smul]

theorem Signal.map {μ : Measure ℝ} {T D L : ℝ} {K : M ι}
    (h : Signal μ T D L β H K W) (f : M ι →⋆ₐ[ℂ] M κ) :
    Signal μ T D L β (f H) (f K) (f W) := by
  have he (X Y : M ι) : gibbs (f X) β (f Y) = gibbs X β Y := gibbs_hom f.toAlgHom X Y β
  have hv (t : ℝ) : evo (f H) t (f W) = f (evo H t W) := (evo_hom f.toAlgHom H W t).symm
  intro t ht
  rw [hv,symPair,← star_eq_conjTranspose,← map_star,← map_mul,← map_mul,he,he,
    star_eq_conjTranspose]
  exact h t ht

def View (η : Bond d) (q : One d) (B : ℝ) (r N : ℕ) (k : ℝ) (H W : M ι) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nonempty α)
    (n : ℕ) (b : Bool) (X : Joint α d (edges n+1)) (i : ℕ → Fin (edges n))
    (f : Joint α d (edges n+1) →⋆ₐ[ℂ] M ι),
    Perturbation (endSite b (edges n)) X B ∧ CentralBlock i N r ∧
    H = f (free η α (edges n)+X) ∧ W = f (plane k N (indexOp α (density η q) i))

omit [Nonempty ι] in
theorem View.herm (h : View η q B r N k H W) : Hᴴ = H := by
  obtain ⟨_,_,_,_,_,_,_,_,f,hx,_,rfl,_⟩ := h
  rw [← star_eq_conjTranspose,← map_star,star_eq_conjTranspose,hx.hermitian η]

theorem View.central {X : Joint α d (edges n+1)} {b : Bool} {i : ℕ → Fin (edges n)}
    (hx : Perturbation (endSite b (edges n)) X B) (hi : CentralBlock i N r) :
    View η q B r N k (free η α (edges n)+X) (plane k N (indexOp α (density η q) i)) :=
  ⟨α,inferInstance,inferInstance,inferInstance,n,b,X,i,StarAlgHom.id ℂ _,hx,hi,rfl,rfl⟩

omit [Nonempty ι] in
theorem View.bound (h : View η q B r N k H W) : ‖W‖ ≤ (N:ℝ)*‖η.jcur2 q‖ := by
  obtain ⟨α,_,_,_,_,_,_,_,f,_,_,_,rfl⟩ := h
  refine (NonUnitalStarAlgHom.norm_apply_le _ _).trans ?_
  rw [plane]
  refine (norm_sum_le_of_le _ (n:=fun _ => ‖η.jcur2 q‖) ?_).trans_eq (by simp)
  intro a _
  rw [norm_smul,norm_ph,one_mul,indexOp]
  exact (norm_siteHom _ _).trans ((norm_place ..).trans_eq (by rw [density_eq]))

def centralIndex (n N : ℕ) (hn : N ≤ n) (a : ℕ) : Fin (edges n) :=
  ⟨n+1+min a N,by unfold edges;omega⟩

theorem central_block (hn : N+4*r+4 ≤ n) :
    CentralBlock (centralIndex n N (by omega)) N r := by
  constructor
  · intro a ha
    simp only [Inside,centralIndex,edges]
    omega
  · intro a ha
    simp [centralIndex,show min a N = a from min_eq_left ha.le]

theorem view_signal (G : GibbsLimit η β) (hc : η.Conserves q)
    (hp : 0 < G.susceptibility q) (hq : qᴴ = q) (B : ℝ) :
    ∃ S D : ℝ, 1 ≤ S ∧ 0 < D ∧ ∀ a : ℕ, 4 ≤ a → ∀ᶠ r : ℕ in atTop,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {k T : ℝ} {H W : M ι}, View η q B r (r^a) k H W → 0 < T → S*T ≤ r →
      Signal ((G.charge q hc hp).spectrum.symm.I k) T D (↑(r^a)*G.susceptibility q) β H H W := by
  obtain ⟨S,D,hs,hd,h⟩ := plane_signal G hc hp (density_eq η q) (density_star η hq) B
  refine ⟨S,D,hs,hd,fun a ha => ?_⟩
  filter_upwards [h a ha] with r hr
  intro ι _ _ _ k T H W hv ht htr
  obtain ⟨_,_,_,_,_,_,_,_,f,hx,hi,rfl,rfl⟩ := hv
  exact (hr hx hi k T ht htr).map f

def realized {f : Kpz.Yangian.One d} (G : GibbsLimit η β f) (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (k : ℝ) : Realization ((G.charge q hc hp).spectrum.symm.I k) :=
  timeSum.symmetric (μ:=(G.charge q hc hp).spectrum.I)
    (G.realization q hc hp k) (G.realization q hc hp (-k))

end Kpz.ThermalTransport.FiniteRow
