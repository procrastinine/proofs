import Kpz.Headline.OpenSeparation

/-!
# A single probe gives the separation for all charges

The common scaling theorem gives the same thermodynamic correlation
for every admissible charge. A strict late-time gap for one probe
therefore passes to the limiting profile, to all charges and to all
sufficiently long open chains.
-/

noncomputable section

open Real Matrix Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline

variable {d : ℕ} {q₀ : Matrix (Fin d) (Fin d) ℂ} {w : ℝ → ℝ}

theorem CommonScaling.all_from_one (h : CommonScaling) (hd : 2 ≤ d)
    (h₀ : q₀ᴴ = q₀) (hn₀ : q₀ ≠ 0) (ht₀ : trace q₀ = 0)
    (he : Excludes q₀ w) :
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      Distinct q w ∧ Excludes q w ∧
      ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n → BandGap (finiteRescaled q n N) w := by
  obtain ⟨c,_,hc,_⟩ := h d hd
  obtain ⟨c',F,hc',_,_,_,hlim,huni,_⟩ := h.transform hd h₀ hn₀ ht₀
  rw [hc'.unique (hc q₀ h₀ hn₀ ht₀)] at hlim huni
  have hed := he.2 c (hc q₀ h₀ hn₀ ht₀)
  have hgap : BandGap F w := by
    obtain ⟨N,hN,hU⟩ := (hed.1.and (huni (1/10^9) (by norm_num))).exists
    exact hN.transfer fun k hk => by rw [abs_sub_comm]; exact hU k hk
  intro q hh hn ht
  have hq : Thermodynamic q c := hc q hh hn ht
  have hex : Excludes q w := by
    refine ⟨⟨c,hq⟩,?_⟩
    intro c' h'
    rwa [h'.unique hq]
  refine ⟨⟨c,F,hq,hlim,hgap,?_⟩,hex,hex.finite hd hh hn ht⟩
  filter_upwards [hed.1] with N hN
  exact hN.transfer (by intros; simp)

end Kpz.Headline
