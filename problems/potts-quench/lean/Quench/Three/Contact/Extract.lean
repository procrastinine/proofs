module

public import Quench.Three.Spin.Control
public import Quench.Three.Contact.Limit
public import Quench.Three.Contact.Thin
public import Quench.Three.Contact.Window
public import Quench.Potts.Contact.Ceiling

/-!
# Vacuum profiles along unrestricted sequences of ring sizes

Compactness of the spin table and the rotation identity supply the
axis law on each ultrafilter. We keep the amplitude because the
normalization is a maximum over all shorter circumferences.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Real SpinTorus FK Spectral RowSpectrum Modular
open Contact (Ratio)

local notation "η₀" => (4/15:ℝ)
local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)

variable {f : Colour → ℝ} {γ ζ z a p c C : ℝ}
variable {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N L M J : ι → ℕ}

theorem spin_reference (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    Reference f γ₀ ζ₀ :=
  ⟨hf,hv,by norm_num,by linarith [pi_lt_d2],by norm_num⟩

theorem reference_table (h : Reference f γ ζ) (hu : ζ+γ < 2)
    [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)}
    (hn : Tendsto N v atTop) (ho : ∀ i, (S i).Orthonormal) :
    ∃ (w : ℕ → Weights) (a : ℝ), HasTable v S f (fun i => ceiling f γ (N i)) (w 0) ∧
      Control w (ζ+γ) ∧ 0 ≤ a ∧ HasProfile (w 0) a := by
  have h₁ : ∀ᶠ i in v, (1:ℝ)*N i ≤ N i := .of_forall fun _ => by simp
  have h₂ : ∀ᶠ i in v, (N i:ℝ) ≤ 1*N i := .of_forall fun _ => by simp
  obtain ⟨w,hw⟩ := h.compact one_pos one_pos hn h₁ h₂ ho
  obtain ⟨W,rfl,hW⟩ := h.control one_pos one_pos hn hn h₁ h₂ ho hw
  obtain ⟨a,ha,hp⟩ := hW.profile h.positive (by linarith)
  exact ⟨W,a,hw,hW,ha,hp⟩

theorem select_rows (N : ι → ℕ) :
    ∃ S : ∀ i, RowSpectrum Colour (N i), ∀ i, (S i).Orthonormal := by
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨S,hS,_⟩ := exists_orthonormal Colour (N i) (finRotate 3)
  exact ⟨S,hS⟩

theorem contact_eventually {P : ι → Prop}
    (h : ∀ v : Ultrafilter ι, (v : Filter ι) ≤ l → ∀ᶠ i in v, P i) : ∀ᶠ i in l, P i := by
  by_contra hh
  obtain ⟨v,hv⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp (not_eventually.mp hh))
  have h₁ := h v (le_inf_iff.mp hv).1
  have h₂ : ∀ᶠ i in v, ¬ P i := le_principal_iff.mp (le_inf_iff.mp hv).2
  obtain ⟨i,hi,hi'⟩ := (h₁.and h₂).exists
  exact hi' hi

theorem ratio_large (hn : Tendsto N l atTop) (hr : Ratio l L N p) (hp : 0 < p) :
    Tendsto L l atTop := by
  unfold Ratio at hr
  refine (tendsto_natCast_atTop_iff (R := ℝ)).mp
    ((hr.pos_mul_atTop hp (tendsto_natCast_atTop_atTop.comp hn)).congr' ?_)
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ (by positivity)

theorem always_positive (hn : Tendsto N l atTop) :
    ∃ L : ι → ℕ, (∀ i, NeZero (L i)) ∧ L =ᶠ[l] N := by
  refine ⟨fun i => max 1 (N i),fun i => ⟨show max 1 (N i) ≠ 0 by omega⟩,?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
  exact max_eq_right hi

theorem ratio_self (hn : Tendsto N l atTop) : Ratio l N N 1 := by
  unfold Ratio
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact (div_self (by positivity)).symm

theorem ratio_congr (h : Ratio l L N p) (hL : M =ᶠ[l] L) : Ratio l M N p := by
  unfold Ratio at *
  exact h.congr' (hL.mono fun i hi => by simp only [hi])

end Quench.Potts.Three.Magnetic
end
