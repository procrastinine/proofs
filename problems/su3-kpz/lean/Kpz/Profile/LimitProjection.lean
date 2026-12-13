import Kpz.Profile.CoherentFrame
import Kpz.Profile.WaveGate
import Kpz.Rows.ChargeRow
import Kpz.Setting.SwapBond
import Kpz.Setting.Support

/-!
# Finite projections at the cut

For an observable supported on the left of a cut, tracing away the
sites beyond a finite buffer gives a matrix on that buffer. Tensoring
it with an identity on the register preserves its normalized
Hilbert–Schmidt norm. As the buffer grows, the scalar products of the
resulting matrices converge to the tracial scalar product.
-/
noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]


omit [Nonempty α] in
lemma trace_auxiliary (B : Matrix α α ℂ) :
    tauA (auxHom α β B) = tauA B := by
  rw [tauA,tauA,trace_auxHom,Fintype.card_prod,Nat.cast_mul]
  have hb : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ hb]

omit [Nonempty β] in
lemma trace_site (B : Matrix β β ℂ) :
    tauA (siteHom α β B) = tauA B := by
  rw [tauA,tauA,trace_siteHom,Fintype.card_prod,Nat.cast_mul,mul_comm (Fintype.card α : ℂ)]
  have ha : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ ha]

omit [Nonempty α] in
lemma norm_auxiliary (B : Matrix α α ℂ) :
    normalizedHS (auxHom α β B) = normalizedHS B := by
  apply (sq_eq_sq₀ (normalizedHS_nonneg _) (normalizedHS_nonneg _)).mp
  rw [normalizedHS_sq,normalizedHS_sq,conjTranspose_auxHom,← map_mul,trace_auxiliary]

omit [Nonempty β] in
lemma norm_site (B : Matrix β β ℂ) :
    normalizedHS (siteHom α β B) = normalizedHS B := by
  apply (sq_eq_sq₀ (normalizedHS_nonneg _) (normalizedHS_nonneg _)).mp
  rw [normalizedHS_sq,normalizedHS_sq,conjTranspose_siteHom,← map_mul,trace_site]

def cutMat (n : ℕ) (v : Hs d) : Matrix (Cfg d n) (Cfg d n) ℂ :=
  toMat (1 - (n : ℤ)) n v

variable (α) in
def project (n : ℕ) (v : Hs d) : Matrix (α × Cfg d n) (α × Cfg d n) ℂ :=
  siteHom α (Cfg d n) (cutMat n v)

omit [Nonempty α] in
lemma project_add (n : ℕ) (v w : Hs d) :
    project α n (v+w) = project α n v + project α n w := by
  rw [project,cutMat,toMat_add,map_add]; rfl

omit [Nonempty α] in
lemma project_zero (n : ℕ) : project α n (0 : Hs d) = 0 := by
  simpa using (project_add (α := α) n (0 : Hs d) 0).symm

lemma norm_project (n : ℕ) (v : Hs d) :
    normalizedHS (project α n v) = ‖EL (Iv (1-(n:ℤ)) n) v‖ := by
  rw [project,cutMat,norm_site,normalizedHS_eq_nrmA,← norm_emb (1-(n:ℤ)),emb_toMat]

lemma tendsto_EL {v : Hs d} (hv : v ∈ HL (Set.Iic 0)) :
    Tendsto (fun n : ℕ => EL (Iv (1-(n:ℤ)) n) v) atTop (𝓝 v) := by
  have he : ∀ n : ℕ, EL (Iv (1-((n+1:ℕ):ℤ)) (n+1)) v =
      EL (Iv (-(n:ℤ)) (2*n+1)) v := by
    intro n
    apply ext_coef
    intro w
    by_cases hn : SuppIn (Iv (1-((n+1:ℕ):ℤ)) (n+1)) w
    · have hb : SuppIn (Iv (-(n:ℤ)) (2*n+1)) w := hn.mono fun x hx => by
        simp only [Iv,Set.mem_ofPred_eq] at hx ⊢; push_cast at hx ⊢; omega
      rw [EL,EL,cproj_apply_pos _ hn,cproj_apply_pos _ hb]
    rw [EL,EL,cproj_apply_neg _ hn]
    by_cases hb : SuppIn (Iv (-(n:ℤ)) (2*n+1)) w
    · rw [cproj_apply_pos _ hb]
      symm
      apply hv w
      intro h
      apply hn
      intro x hx
      have hp := hb hx
      have hq := h hx
      simp only [Iv,Set.mem_ofPred_eq,Set.mem_Iic] at hp hq ⊢
      push_cast at hp ⊢
      omega
    rw [cproj_apply_neg _ hb]
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (tendsto_EL_box v).congr fun n => (he n).symm

lemma project_pair (v w : Hs d) (n : ℕ) :
    tauA ((project α n v)ᴴ * project α n w) =
      ⟪EL (Iv (1-(n:ℤ)) n) v, EL (Iv (1-(n:ℤ)) n) w⟫_ℂ := by
  rw [project,project,conjTranspose_siteHom,← map_mul,trace_site,
    ← emb_toMat,← emb_toMat,inner_emb,tauA]
  have hc : (Fintype.card (Cfg d n) : ℂ) = (d : ℂ)^n := by
    exact_mod_cast (card_Cfg (d := d) (r := n))
  rw [hc]
  rfl

variable {G : Gate α d} {Q : Matrix α α ℂ} {q : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ}

lemma bn_centered (G : Gate α d) (hQ : trace Q = 0) (n : ℤ) :
    G.bn Q n ∈ H0 := by
  have hW (s : Set ℤ) : SuppIn s (0 : Word d) := by simp [SuppIn]
  rw [mem_H0,bn_apply,G.bnc_eq (k := 0) (hW _) (hW _),bnk,chn,tauA,hQ,mul_zero]

lemma bn_translate (G : Gate α d) (Q : Matrix α α ℂ) (m : ℤ) :
    G.bn Q m = Sh m (G.bn Q 0) := by
  apply ext_coef
  intro w
  rw [Sh_apply,bn_apply,bn_apply]
  have he : SuppIn (Set.Iic 0) (shW (-m) w) ↔ SuppIn (Set.Iic m) w := by
    simp only [SuppIn,support_shW,Set.subset_def,Set.mem_image,Set.mem_Iic]
    constructor
    · intro h x hx
      have := h (x + -m) ⟨x,hx,rfl⟩
      omega
    · rintro h x ⟨y,hy,rfl⟩
      have := h y hy
      omega
  by_cases hw : SuppIn (Set.Iic m) w
  · let k := Kpz.Setting.bd w + m.natAbs + 1
    have hk : SuppIn (Set.Ici (m+1-(k:ℤ))) w := by
      intro x hx
      have hx' := natAbs_le_bd (Finset.mem_coe.mp hx)
      simp only [Set.mem_Ici,k]; omega
    have hk' : SuppIn (Set.Ici (0+1-(k:ℤ))) (shW (-m) w) := by
      rw [SuppIn,support_shW]
      rintro x ⟨y,hy,rfl⟩
      have := hk hy
      simp only [Set.mem_Ici] at this ⊢; omega
    have hl : lout (shW (-m) w) = fun x => lout w (x - (-m)) := by
      funext x
      simp only [lout,shW_apply]
    rw [G.bnc_eq hw hk,G.bnc_eq (he.mpr hw) hk',bnk,bnk,hl,
      show (0:ℤ)+1-(k:ℤ) = (m+1-k)+ -m by ring]
    exact congrArg tauA (G.chn_shift (fun _ => 1) (lout w) (-m) k _ Q).symm
  rw [bnc,bnc,ite_eq_right hw,ite_eq_right (mt he.mp hw)]

lemma cutMat_bn (h : G.ChargeGate Q q lam) (n : ℕ) :
    cutMat n (G.bn Q 0) =
      ptrA (G.Ugᴴ * auxHom α (Cfg d n) Q * G.Ug) := by
  rw [cutMat,G.toMat_bn h (by omega),show (0 - (1-(n:ℤ)+n-1)).toNat = 0 by omega,
    pow_zero,one_smul,Tb,map_one,Matrix.mul_one]

end Kpz.Profile.Cut
