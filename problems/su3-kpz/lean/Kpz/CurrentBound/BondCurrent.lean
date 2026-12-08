import Kpz.CurrentBound.BlockFc
import Kpz.CurrentBound.LocalCurrent

/-!
# The bond current and prop:block in the form of the manuscript

For a traceless Hermitian `q ≠ 0`, `χ = d^{-1} Tr q²` and a bond `{y, y+1} ⊂ I`:

* `jcur q y y' = i(q_y - q_{y'}) P_{yy'}` (eq:current), `xcur = jcur/√χ` (`= S^y x`);
* `xcur_mem_Ac` — it lies in the adjoint component (`q ↦ j(q)` is equivariant);
* `PS_xcur`, `Pi_two_xcur` — its partial traces at `y`, `y'` vanish (lem:charge-current(iii)),
  so it lies in `Ran P_{{y,y'}} ⊂ Ran P_2`;
* `nrmA_xcur` — `nrm x = √2` (lem:charge-current(ii));
* `prop_block` — `nrm(𝒯_I^n S^y x) ≤ √2 ρ_d^n + C √r λ^{J/2}` with `C = 8√2/(1-ρ_d)`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.CurrentBound

open Kpz.Lax

/-! ### The bond current in `𝒜_I ∩ Ran P_2` -/

variable {d s r : ℕ} [NeZero d]

/-- The equivariant map `q ↦ 1 ⊗ j(q)`. -/
def jcurL (y y' : Fin r) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Big d s r) (Big d s r) ℂ where
  toFun q := siteHom (SymIdx d s) (Cfg d r) (jcur q y y')
  map_add' q₁ q₂ := by
    rw [← map_add]; congr 1
    unfold jcur; rw [loc_add, loc_add, ← smul_add, ← add_mul]; congr 2; abel
  map_smul' c q := by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    unfold jcur; rw [loc_smul, loc_smul, ← smul_sub, smul_mul_assoc, smul_comm]

lemma jcurL_eqv (y y' : Fin r) : IsEqv d s r (jcurL y y') := by
  refine ⟨fun q => VComm_siteHom _, fun g hg q => ?_⟩
  show siteHom (SymIdx d s) (Cfg d r) (jcur (g * q * gᴴ) y y')
    = Gs g * siteHom (SymIdx d s) (Cfg d r) (jcur q y y') * Gs gᴴ
  unfold Gs
  rw [← map_mul, ← map_mul, conj_tp_jcur hg]

lemma xcur_mem_Ac {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q = 0) (y y' : Fin r) :
    siteHom (SymIdx d s) (Cfg d r) (xcur q y y') ∈ Ac d s r := by
  unfold xcur
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨jcurL y y', jcurL_eqv y y', q, hq, rfl⟩)

lemma Uptr_siteHom (j : Fin r) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ((Fc d s r).U j).ptr (siteHom (SymIdx d s) (Cfg d r) Y)
      = siteHom (SymIdx d s) (Cfg d r) ((siteMU j).ptr Y) := by
  unfold MU.ptr
  simp only [Fc_U_E, siteMU_E, map_smul, map_sum, map_mul]

lemma PS_xcur {q : Matrix (Fin d) (Fin d) ℂ} {y y' : Fin r} (hyy : y ≠ y') :
    (Fc d s r).PS {y, y'} (siteHom (SymIdx d s) (Cfg d r) (xcur q y y'))
      = siteHom (SymIdx d s) (Cfg d r) (xcur q y y') := by
  set X := siteHom (SymIdx d s) (Cfg d r) (xcur q y y') with hX
  have hpi : ∀ k, (Fc d s r).pi {y, y'} k X = X := by
    intro k
    rw [Frame.pi_apply, hX, Uptr_siteHom]
    unfold xcur
    rw [MU.ptr_smul]
    by_cases hk : k ∈ ({y, y'} : Finset (Fin r))
    · rw [if_pos hk]
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · rw [ptr_jcur_left hyy, smul_zero, map_zero, sub_zero]
      · rw [Finset.mem_singleton.mp hk', ptr_jcur_right hyy, smul_zero, map_zero, sub_zero]
    · rw [if_neg hk]
      have hky : k ≠ y := fun h => hk (h ▸ Finset.mem_insert_self _ _)
      have hky' : k ≠ y' := fun h => hk (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [(siteMU k).ptr_of_comm (comm_jcur hky hky' q)]
  have hl : ∀ l : List (Fin r), (Fc d s r).PSl {y, y'} l X = X := by
    intro l; induction l with
    | nil => rfl
    | cons k l ih => rw [Frame.PSl_cons, ih, hpi]
  exact hl (lI r)

lemma Pi_two_xcur {q : Matrix (Fin d) (Fin d) ℂ} {y y' : Fin r} (hyy : y ≠ y') :
    (Fc d s r).Pi 2 (siteHom (SymIdx d s) (Cfg d r) (xcur q y y'))
      = siteHom (SymIdx d s) (Cfg d r) (xcur q y y') := by
  have hT : ({y, y'} : Finset (Fin r)) ∈ univ.filter (fun S : Finset (Fin r) => S.card = 2) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.card_pair hyy⟩
  have e : ∀ S : Finset (Fin r), (Fc d s r).PS S (siteHom (SymIdx d s) (Cfg d r) (xcur q y y'))
      = if S = {y, y'} then siteHom (SymIdx d s) (Cfg d r) (xcur q y y') else 0 := by
    intro S
    conv_lhs => rw [← PS_xcur (s := s) hyy]
    rw [(Fc d s r).PS_PS]
    split_ifs with h
    · rw [h, PS_xcur hyy]
    · rfl
  unfold Frame.Pi Frame.PSset
  rw [Finset.sum_congr rfl (fun S _ => e S), Finset.sum_ite_eq', if_pos hT]

/-! ### prop:block -/

/-- **prop:block**, in the form of the manuscript: for `d ≥ 2`, `J ≥ 2`, an interval
`I` of `r ≥ 3` sites, `λ = C_⋆(J+1)^{3/2}√r/s ≤ ε₀` and `(J+1)/√(s+1) ≤ ε₀`, every bond
`{y, y+1} ⊂ I` and `n ≥ 0`: `nrm(𝒯_I^n S^y x) ≤ √2 ρ_d^n + C √r λ^{J/2}`, `C = 8√2/(1-ρ_d)`.
Here `S^y x = j_y/√χ` for any traceless Hermitian `q ≠ 0`. -/
theorem prop_block (hd : 2 ≤ d) {J : ℕ} (hJ : 2 ≤ J) (hr : 3 ≤ r)
    (hlam : lamB d r s J ≤ eps0B d)
    (hJs : ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ eps0B d)
    {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hqt : trace q = 0)
    (y : Fin r) (hy : y.val + 1 < r) (n : ℕ) :
    nrmA ((Tc (s := s) univ)^[n] (xcur q y ⟨y.val + 1, hy⟩))
      ≤ Real.sqrt 2 * rho d ^ n
        + Real.sqrt 2 * CblkB d * Real.sqrt r * lamB d r s J ^ ((J : ℝ) / 2) := by
  set y' : Fin r := ⟨y.val + 1, hy⟩ with hy'
  have hyy : y ≠ y' := by
    intro h; have := congrArg Fin.val h; rw [hy'] at this; simp at this
  have hb := block_Fc (s := s) hd hJ hr hlam hJs (xcur_mem_Ac hqt y y') (Pi_two_xcur hyy) n
  rw [chan_iter, hn_siteHom, hn_siteHom] at hb
  have hc : 0 < Real.sqrt (Fintype.card (SymIdx d s)) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  set K := rho d ^ n + CblkB d * Real.sqrt r * lamB d r s J ^ ((J : ℝ) / 2) with hK
  have hb' : hn ((Tc (s := s) univ)^[n] (xcur q y y')) ≤ K * hn (xcur q y y') := by
    have : Real.sqrt (Fintype.card (SymIdx d s)) * hn ((Tc (s := s) univ)^[n] (xcur q y y'))
        ≤ Real.sqrt (Fintype.card (SymIdx d s)) * (K * hn (xcur q y y')) := by
      calc _ ≤ K * (Real.sqrt (Fintype.card (SymIdx d s)) * hn (xcur q y y')) := hb
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hc
  have hD : 0 < Real.sqrt ((d : ℝ) ^ r) := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  rw [nrmA_eq, div_le_iff₀ hD]
  refine hb'.trans (le_of_eq ?_)
  rw [hn_xcur hqH hq0 hqt hyy, hK]
  ring

end Kpz.CurrentBound
