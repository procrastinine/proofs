import Kpz.ThermalPressure.KernelIrreducible
import Kpz.ThermalDefect.ChannelAbsorption

/-!
# Absorption by a unitary pair of rows

At two rapidities in the strip the gates of two rows need not be unitary.
When a change of basis on the registers makes their product unitary, the
product is an exchange of a level-one charge for the two registers
together. Only scalars commute with this charge and the total spin, so a
long buffer of such gates turns every register matrix into a scalar, up to
an exponentially small remainder.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.ThermalDefect Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalRegister (Intertwines)
open scoped Kronecker ComplexOrder

namespace Kpz.ThermalPressure.Kernel

variable {d N : ℕ} {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : LaxFamily.Rep G ι} {B : LaxFamily.Rep G κ}
  {J I J' I' K : Type} [Fintype J] [Fintype I] [Fintype J'] [Fintype I'] [Fintype K]
  {P : PairSpectrum A V J} {C : Coordinates J I}
  {P' : PairSpectrum B V J'} {C' : Coordinates J' I'}

lemma first_register (X : Mat ι) : gA κ (auxHom ι (Fin d) X) =
    auxHom (ι × κ) (Fin d) (auxHom ι κ X) := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,x'⟩
  rw [gA_apply]
  simp only [auxHom_apply,kronecker_apply,Matrix.one_apply]
  ring

lemma second_register (X : Mat κ) : gB ι (auxHom κ (Fin d) X) =
    auxHom (ι × κ) (Fin d) (siteHom ι κ X) := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,x'⟩
  rw [gB_apply]
  simp only [auxHom_apply,siteHom_apply,kronecker_apply,Matrix.one_apply]
  ring

lemma first_site (X : Mat (Fin d)) : gA κ (siteHom ι (Fin d) X) = siteHom (ι × κ) (Fin d) X := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,x'⟩
  rw [gA_apply]
  simp only [siteHom_apply,kronecker_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

lemma second_site (X : Mat (Fin d)) : gB ι (siteHom κ (Fin d) X) = siteHom (ι × κ) (Fin d) X := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,x'⟩
  rw [gB_apply]
  simp only [siteHom_apply,kronecker_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

lemma second_free (Y : PairM κ (Fin d)) (X : Mat ι) :
    Commute (gB ι Y) (auxHom (ι × κ) (Fin d) (auxHom ι κ X)) := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,x'⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,gB_apply,auxHom_apply,Matrix.one_apply,mul_comm]

lemma first_free (Y : PairM ι (Fin d)) (X : Mat κ) :
    Commute (gA κ Y) (auxHom (ι × κ) (Fin d) (siteHom ι κ X)) := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,x'⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type,gA_apply,auxHom_apply,siteHom_apply,
    Matrix.one_apply,mul_comm]

/-- One gate moves the site past a register, with a charge given by the rapidity. -/
lemma site_exchange (h : C.Matches P) (hp : Phases C) {z : ℂ} (hz : RegularPoint z) :
    BlockExchange G (onSite V) 0 (fun a => auxHom ι (Fin d) (A.T a))
      (fun a => auxHom ι (Fin d) (-(z • A.T a))) (spectralGate P C z) := by
  obtain ⟨h₁,h₂⟩ := Channel.spectral_exchange h hp hz
  have ht (a : Fin N) : twist G (onSite V) (fun a => auxHom ι (Fin d) (A.T a)) a =
      -twist G (siteL A) (siteR V) a := by
    rw [twist_flip (fun b c => (aux_site_comm (A.T b) (V.T c)).symm)]
    rfl
  constructor
  · intro a
    rw [add_comm]
    exact h₁ a
  · intro a
    have he : auxHom ι (Fin d) (-(z • A.T a)) = -(z • siteL A a) := by
      rw [map_neg,map_smul]; rfl
    have h₃ := h₂ a
    simp only [Pi.zero_apply,zero_add]
    rw [ht,he]
    calc
      _ = -(spectralGate P C z * (z • siteL A a + twist G (siteL A) (siteR V) a)) := by
        noncomm_ring
      _ = _ := by rw [h₃]; noncomm_ring

/-- The level-one charge of two registers. -/
def pairCharge (A : LaxFamily.Rep G ι) (B : LaxFamily.Rep G κ) (w z : ℂ) (a : Fin N) :
    Mat (ι × κ) :=
  -(w • siteL A a + z • siteR B a + twist G (siteL A) (siteR B) a)

theorem pair_exchange (h : C.Matches P) (hp : Phases C) (h' : C'.Matches P') (hp' : Phases C')
    {w z : ℂ} (hw : RegularPoint w) (hz : RegularPoint z) :
    BlockExchange G (onSite V) 0
      (fun a => auxHom (ι × κ) (Fin d) (siteL A a + siteR B a))
      (fun a => auxHom (ι × κ) (Fin d) (pairCharge A B w z a))
      (ordered (spectralGate P C) (spectralGate P' C') w z) := by
  have h₁ := (site_exchange h hp hw).map (gA κ)
  have h₂ := (site_exchange h' hp' hz).map (gB ι)
  simp only [onSite,first_site,second_site,first_register,second_register,Pi.zero_apply,
    map_zero] at h₁ h₂
  have hj := h₂.join h₁ (fun a => second_free _ _) (fun a => second_free _ _)
    (fun a => first_free _ _) (fun a => first_free _ _)
    (fun b c => Commute.map (show Commute (siteHom ι κ (B.T b)) (auxHom ι κ (A.T c)) from
      (aux_site_comm (A.T c) (B.T b)).symm) (auxHom (ι × κ) (Fin d)))
  convert hj using 1
  · funext a
    simp only [Pi.add_apply,siteL,siteR,map_add,auxHom_apply,siteHom_apply]
    exact add_comm _ _
  · funext a
    simp only [Pi.add_apply,pairCharge]
    have ht : twist G (fun a => auxHom (ι × κ) (Fin d) (siteHom ι κ (B.T a)))
        (fun a => auxHom (ι × κ) (Fin d) (auxHom ι κ (A.T a))) a =
        auxHom (ι × κ) (Fin d) (-twist G (siteL A) (siteR B) a) := by
      rw [← twist_map (auxHom (ι × κ) (Fin d)) (fun a => siteHom ι κ (B.T a))
        (fun a => auxHom ι κ (A.T a)),
        twist_flip (fun b c => (aux_site_comm (A.T b) (B.T c)).symm)]
      rfl
    rw [ht,← map_add,← map_add]
    congr 1
    rw [map_neg,map_neg,map_smul,map_smul]
    simp only [siteL,siteR,auxHom_apply,siteHom_apply]
    abel
  · rfl

/-! ### The charge is a vector -/

lemma spin_vector (b a : Fin N) :
    adM (siteL A b + siteR B b) (siteL A a : PairM ι κ) = Complex.I • ∑ c, (G.f b a c : ℂ) • siteL A c ∧
    adM (siteL A b + siteR B b) (siteR B a : PairM ι κ) = Complex.I • ∑ c, (G.f b a c : ℂ) • siteR B c := by
  constructor
  · have h₀ : (siteR B b : PairM ι κ) * siteL A a = siteL A a * siteR B b :=
      (aux_site_comm (A.T a) (B.T b)).symm
    rw [ad_apply,Matrix.add_mul,Matrix.mul_add,h₀]
    have h₁ : (siteL A b : PairM ι κ) * siteL A a - siteL A a * siteL A b =
        auxHom ι κ (A.T b * A.T a - A.T a * A.T b) := by rw [map_sub,map_mul,map_mul]; rfl
    rw [add_sub_add_right_eq_sub,h₁,A.comm,map_smul,map_sum]
    simp only [map_smul]
    rfl
  · have h₀ : (siteL A b : PairM ι κ) * siteR B a = siteR B a * siteL A b :=
      aux_site_comm (A.T b) (B.T a)
    rw [ad_apply,Matrix.add_mul,Matrix.mul_add,h₀]
    have h₁ : (siteR B b : PairM ι κ) * siteR B a - siteR B a * siteR B b =
        siteHom ι κ (B.T b * B.T a - B.T a * B.T b) := by rw [map_sub,map_mul,map_mul]; rfl
    rw [add_sub_add_left_eq_sub,h₁,B.comm,map_smul,map_sum]
    simp only [map_smul]
    rfl

lemma charge_vector (w z : ℂ) (b a : Fin N) :
    adM (siteL A b + siteR B b) (pairCharge A B w z a) =
      Complex.I • ∑ c, (G.f b a c : ℂ) • pairCharge A B w z c := by
  have hx : adM (siteL A b + siteR B b) (pairX A B) = 0 := by
    have := (show CasimirShift A B (pairX A B) from ⟨0,by simp⟩).spin b
    rw [ad_apply,this.eq,sub_self]
  have hy : adM (siteL A b + siteR B b) (pairY A B a) =
      Complex.I • ∑ c, (G.f b a c : ℂ) • pairY A B c := by
    simp only [pairY,map_sub,(spin_vector b a).1,(spin_vector b a).2,smul_sub,sum_sub_distrib]
  have ht : adM (siteL A b + siteR B b) (twist G (siteL A) (siteR B) a) =
      Complex.I • ∑ c, (G.f b a c : ℂ) • twist G (siteL A) (siteR B) c := by
    simp only [← twist_pair]
    have hj : adM (siteL A b + siteR B b) (adM (pairX A B) (pairY A B a)) =
        adM (adM (siteL A b + siteR B b) (pairX A B)) (pairY A B a) +
          adM (pairX A B) (adM (siteL A b + siteR B b) (pairY A B a)) := by
      simp only [ad_apply]; noncomm_ring
    rw [map_smul,hj,hx,hy]
    simp only [ad_apply,Matrix.zero_mul,Matrix.mul_zero,sub_zero,zero_add,Matrix.mul_smul,
      Matrix.smul_mul,mul_sum,sum_mul,← smul_sub,← sum_sub_distrib,smul_sum,smul_smul]
    exact sum_congr rfl fun c _ => by congr 1; ring
  simp only [pairCharge,map_neg,map_add,map_smul,(spin_vector b a).1,(spin_vector b a).2,ht,
    smul_neg,smul_add,sum_neg_distrib,sum_add_distrib,smul_sum,smul_smul]
  congr 1
  congr 1
  congr 1 <;> exact sum_congr rfl fun c _ => by congr 1; ring

/-! ### Absorption -/

variable [NeZero d] [Nonempty ι] [Nonempty κ] {Q : RationalSquare V}
  {w z : ℂ} {L D : Mat (ι × κ)}

lemma strip_regular (hz : z ∈ strip) : RegularPoint z := Or.inr (le_of_lt hz)

omit [NeZero d] [Nonempty ι] [Nonempty κ] in
/-- In a basis where the pair of gates is unitary, it exchanges the charge of the pair. -/
theorem pair_exchanged (h : C.Matches P) (hp : Phases C) (h' : C'.Matches P') (hp' : Phases C')
    (hlr : L * D = 1) (hrl : D * L = 1) {W : PairM (ι × κ) (Fin d)} (hu : Wᴴ * W = 1)
    (hW : W = auxHom (ι × κ) (Fin d) L * ordered (spectralGate P C) (spectralGate P' C') w z *
      auxHom (ι × κ) (Fin d) D)
    (hw : w ∈ strip) (hz : z ∈ strip) (hl : ∀ a, Commute L (siteL A a + siteR B a)) :
    Exchanged V (fun a => siteL A a + siteR B a) (fun a => L * pairCharge A B w z a * D) W := by
  refine ⟨hu,?_⟩
  have hf : auxHom (ι × κ) (Fin d) L * auxHom (ι × κ) (Fin d) D = 1 := by
    rw [← map_mul,hlr,map_one]
  have hf' : auxHom (ι × κ) (Fin d) D * auxHom (ι × κ) (Fin d) L = 1 := by
    rw [← map_mul,hrl,map_one]
  have he := (pair_exchange h hp h' hp' (strip_regular hw) (strip_regular hz)).map
    (similarity hf hf')
  simp only [similarity_apply] at he
  rw [← hW] at he
  convert he using 1
  · funext a
    rw [onSite,aux_site_comm,Matrix.mul_assoc,hf,Matrix.mul_one]
  · funext a
    change (0 : PairM (ι × κ) (Fin d)) = _
    rw [Pi.zero_apply,Matrix.mul_zero,Matrix.zero_mul]
  · funext a
    rw [← map_mul,← map_mul,(hl a).eq,Matrix.mul_assoc,hlr,Matrix.mul_one]
  · funext a
    rw [← map_mul,← map_mul]

omit [NeZero d] [Nonempty ι] [Nonempty κ] in
lemma Exchanged.rotates {J : Fin N → Mat (ι × κ)} {W : PairM (ι × κ) (Fin d)}
    (h : Exchanged V (fun a => siteL A a + siteR B a) J W) (v : Fin N → ℝ) :
    Commute W (auxHom (ι × κ) (Fin d) (auxHom ι κ (A.act v) + siteHom ι κ (B.act v)) +
      siteHom (ι × κ) (Fin d) (V.act v)) := by
  have he : auxHom (ι × κ) (Fin d) (auxHom ι κ (A.act v) + siteHom ι κ (B.act v)) +
      siteHom (ι × κ) (Fin d) (V.act v) = ∑ a, (v a:ℂ) •
        (onSite V a + auxHom (ι × κ) (Fin d) (siteL A a + siteR B a)) := by
    simp only [LaxFamily.Rep.act,map_add,map_sum,map_smul,smul_add,sum_add_distrib]
    rw [add_comm]
    rfl
  rw [he]
  exact Commute.sum_right _ _ _ fun a _ => (h.block.spin a).smul_right _

/-- The row of a unitary pair of gates absorbs register matrices. -/
theorem pair_absorbs {S : PairSpectrum A B K} (hS : S.Apart) (hv : 0 < V.cT)
    (h : C.Matches P) (hp : Phases C) (h' : C'.Matches P') (hp' : Phases C')
    (hlr : L * D = 1) (hr : D * L = 1) {R : Gate (ι × κ) d}
    (hR : R.R = auxHom (ι × κ) (Fin d) L * ordered (spectralGate P C) (spectralGate P' C') w z *
      auxHom (ι × κ) (Fin d) D)
    (hw : w ∈ strip) (hz : z ∈ strip) (hl : ∀ a, Commute L (siteL A a + siteR B a)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ R.Absorbs c₁ c₂ 1 := by
  have hd (a : Fin N) : Commute D (siteL A a + siteR B a) := by
    calc
      _ = D * (siteL A a + siteR B a) * (L * D) := by rw [hlr,Matrix.mul_one]
      _ = D * ((siteL A a + siteR B a) * L) * D := by simp only [Matrix.mul_assoc]
      _ = (D * L) * (siteL A a + siteR B a) * D := by rw [← (hl a).eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hr,Matrix.one_mul]
  refine (pair_exchanged h hp h' hp' hlr hr R.unit_left hR hw hz hl).absorbs hv
    (fun a => ?_) (fun b a => ?_) fun X hx hj => ?_
  · simp only [siteL,siteR,conjTranspose_add,conjTranspose_kronecker,A.herm,B.herm,
      conjTranspose_one]
  · have hc := charge_vector (A:=A) (B:=B) w z b a
    calc
      _ = L * adM (siteL A b + siteR B b) (pairCharge A B w z a) * D := by
        rw [ad_apply,ad_apply,Matrix.mul_sub,Matrix.sub_mul]
        congr 1
        · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← (hl b).eq]; simp only [Matrix.mul_assoc]
        · rw [Matrix.mul_assoc _ D,(hd b).eq]; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hc]
        simp only [Matrix.mul_smul,Matrix.smul_mul,mul_sum,sum_mul]
  · have hδ : |((w-z)/2).im| < 1/2 := by
      have hi := wide_sub hw hz
      change |(w-z).im| < 1 at hi
      rw [show ((w-z)/2).im = (w-z).im/2 by simp,abs_div,abs_two]
      linarith
    have ht (a : Fin N) : Commute (D * X * L) (siteL A a + siteR B a) :=
      ((hd a).mul_left (hx a)).mul_left (hl a)
    have hq (a : Fin N) : Commute (D * X * L) (pairCharge A B w z a) := by
      have he := (hj a).eq
      calc
        _ = D * (X * (L * pairCharge A B w z a * D)) * L := by
          simp only [Matrix.mul_assoc,hr,Matrix.mul_one]
        _ = D * (L * pairCharge A B w z a * D * X) * L := by rw [he]
        _ = (D * L) * pairCharge A B w z a * (D * X * L) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hr,Matrix.one_mul]
    obtain ⟨c,hc⟩ := hS.scalar hδ ht fun a => by
      have he : ((w-z)/2) • pairY A B a + twist G (siteL A) (siteR B) a =
          -(pairCharge A B w z a) - ((w+z)/2) • (siteL A a + siteR B a) := by
        rw [pairCharge,pairY]; module
      rw [he]
      exact (hq a).neg_right.sub_right ((ht a).smul_right _)
    refine ⟨c,?_⟩
    calc
      X = L * (D * X * L) * D := by
        rw [show L * (D * X * L) * D = (L * D) * X * (L * D) by simp only [Matrix.mul_assoc],hlr,
          Matrix.one_mul,Matrix.mul_one]
      _ = _ := by rw [hc,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hlr]

section
open Kpz.ThermalHierarchy Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement

variable {m : ℕ} [NeZero m] {c : Flows}

/-- A unitary pair of gates forgets the state of its registers. -/
theorem pair_fresh {S : PairSpectrum A B K} (hS : S.Apart) (hn : 0 < V.cT)
    (h : C.Matches P) (hp : Phases C) (h' : C'.Matches P') (hp' : Phases C')
    (M : Metric (Channel.row Q h hp) (Channel.row Q h' hp') w z L D)
    (hw : w ∈ strip) (hz : z ∈ strip) (hl : ∀ a, Commute L (siteL A a + siteR B a))
    (hc : width c + 1 ≤ m) : Fresh (Q.cellEnergy hc) 1 (cellGate M.site m) := by
  obtain ⟨c₁,c₂,h₁,h₂,ha⟩ :=
    pair_absorbs hS hn h hp h' hp' M.left M.right (R:=M.site) rfl hw hz hl
  exact fresh_of_absorbs _ _ (Reach.cell_absorbs ha h₁.le m)
    (mul_pos h₂ (Nat.cast_pos.mpr (NeZero.pos m))) zero_lt_one

/-- The physical row of a unitary pair of gates, at any finite temperature. -/
theorem pair_cut {S : PairSpectrum A B K} (hS : S.Apart) (hn : 0 < V.cT)
    (h : C.Matches P) (hp : Phases C) (h' : C'.Matches P') (hp' : Phases C')
    (M : Metric (Channel.row Q h hp) (Channel.row Q h' hp') w z L D)
    (hw : w ∈ strip) (hz : z ∈ strip) (hl : ∀ a, Commute L (siteL A a + siteR B a))
    (hc : width c + 1 ≤ m) (g : GibbsLimit (Q.cellEnergy hc) 1) {v : Fin N → ℝ}
    (hv : V.act v ≠ 0) :
    ∃ X : g.PhysicalCut (cellSpin (V.act v) m),
      Realizes (cellGate M.site m) (auxHom ι κ (A.act v) + siteHom ι κ (B.act v)) X ∧
      ∀ T : Train (Q.cellEnergy hc) (cellGate M.site m), T.Compresses g X.T := by
  have hf := pair_fresh hS hn h hp h' hp' M hw hz hl hc
  have hr := (pair_exchanged h hp h' hp' M.left M.right M.site.unit_left rfl hw hz hl).rotates v
  have hχ := g.susceptibility_positive _ (cellSpin_trace (V.ntr_act v))
    (cellSpin_ne_zero (V.ntr_act v) hv)
  obtain ⟨X,h₃,h₄,h₅⟩ := hf.physicalCut (M.train hc) g (Q.cell_conservation hc v) hχ (rotate_group hr m)
  exact ⟨X,⟨h₃,h₄,h₅⟩,fun U => U.compresses hf.buffered (X.row h₄)⟩

end

end Kpz.ThermalPressure.Kernel
