import Mie.Common

noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
open Mie.Star
set_option maxHeartbeats 1000000
variable {F : Finset E} {p q u v y z : E} {m n : ℝ}

lemma Diag.ne (h : Diag u v) : u ≠ v := by
  rintro rfl
  have t := h.1
  rw [dist_self] at t; norm_num at t

lemma Octa.lower (h : Octa p q y z u v) (hp : p ∈ F) (hq : q ∈ F)
    (hy : y ∈ F) (hz : z ∈ F) : 4 ≤ (commonSites F u v).card := by
  have sub : ({p,q,y,z} : Finset E) ⊆ commonSites F u v := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rw [in_common]
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨hp,h.right.iu.symm,h.right.iv.symm⟩
    · exact ⟨hq,h.right.ju.symm,h.right.jv.symm⟩
    · exact ⟨hy,h.base.iu.symm,h.base.iv.symm⟩
    · exact ⟨hz,h.base.ju.symm,h.base.jv.symm⟩
  have hc : ({p,q,y,z} : Finset E).card = 4 := by
    simp [h.left.ij.ne,h.left.iu.1,h.left.iv.1,h.left.ju.1,h.left.jv.1,h.left.uv.ne]
  exact hc.ge.trans (card_le_card sub)

namespace Star.Fan
variable (f : Fan F p) {a b : I}

set_option maxRecDepth 8192 in
lemma cap_count : ∀ h a b, D h a b = 18 →
    (univ.filter (fun i : I => D h a i ≤ 18 ∧ D h b i ≤ 18)).card = 4 := by decide +kernel

lemma cap_four (H : Ground.L12) (s : Steep m n) (hd : Deep n F p 5) (hp : p ∈ F)
    (h : D f.h a b = 18) {S : Finset E} (sub : S ⊆ first F p)
    (r : ∀ z ∈ S, dist (f.v a) z ≤ 1.5 ∧ dist (f.v b) z ≤ 1.5) : S.card ≤ 4 := by
  let T := univ.filter (fun i : I => D f.h a i ≤ 18 ∧ D f.h b i ≤ 18)
  have hin : S ⊆ T.image f.v := by
    intro z hz
    obtain ⟨i,rfl⟩ := f.get (sub hz)
    obtain ⟨h₁,h₂⟩ := r _ hz
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,f.code_of_le H s hd hp h₁,
      f.code_of_le H s hd hp h₂⟩,rfl⟩
  exact (card_le_card hin).trans (card_image_le.trans (cap_count _ _ _ h).le)

lemma common_four (H : Ground.L12) (s : Steep m n) (hd : Deep n F p 7) (hp : p ∈ F)
    (h : D f.h a b = 18) : (commonSites F (f.v a) (f.v b)).card = 4 := by
  have h₅ := hd.restrict p (r := 5) (by norm_num)
  obtain ⟨i,hi,j,hj,k,hk,hc,_⟩ := h₅.diagonal H s hp f h
  have mi := (first_mem.mp hi).1.2
  have mj := (first_mem.mp hj).1.2
  refine le_antisymm ?_ (hc.lower hp hk mi mj)
  have ha := f.radial a
  have hb := f.radial b
  have hu := f.common_good hd a
  have hv := f.common_good hd b
  have lo : 1.41 < dist (f.v a) (f.v b) :=
    f.nonbond h₅ H s hp (by linarith [(f.diagonal h).1])
  have diam {z w} (hz : z ∈ commonSites F (f.v a) (f.v b))
      (hw : w ∈ commonSites F (f.v a) (f.v b)) : dist z w ≤ 1.5 := by
    nlinarith [common_sq s hu hv hz hw]
  have hd' := hd.restrict (f.v a) (r := 5) (by linarith [ha.2.2])
  obtain ⟨g⟩ := (hd'.restrict (f.v a) (r := 3) (by norm_num)).fan H s ha.1
  obtain ⟨o,eo⟩ := g.index hp ha.2.symm
  obtain ⟨r,er⟩ := g.index hk hc.right.ju.symm
  obtain ⟨t,et⟩ := g.index mi hc.base.iu.symm
  have hor : D g.h o r = 18 := g.recognize (k := t)
    (g.bond.mp (by rw [et,eo]; exact hc.left.iu.symm))
    (g.bond.mp (by rw [et,er]; exact hc.left.ju.symm))
    (by rw [eo,er]; exact hc.left.ij)
  apply g.cap_four H s hd' ha.1 hor (fun _ h => (mem_inter.mp h).1)
  intro z hz
  rw [eo,er]
  exact ⟨diam (f.root_common hp) hz,
    diam (in_common.mpr ⟨hk,hc.right.ju.symm,hc.right.jv.symm⟩) hz⟩

def mult (d : ℕ) : ℕ := if d = 18 then 4 else if d = 24 then 3 else if d = 27 then 2 else 1

lemma multiplicity (H : Ground.L12) (s : Steep m n) (hd : Deep n F p 7) (hp : p ∈ F)
    (h : 9 < D f.h a b) : (commonSites F (f.v a) (f.v b)).card = mult (D f.h a b) := by
  by_cases he : D f.h a b = 18
  · rw [f.common_four H s hd hp he,he]; rfl
  · have hu : 24 ≤ D f.h a b := by have := (dist_codes f.h a b).2; omega
    rw [f.common_far H s hd hp hu,mult,ite_eq_right he]
end Star.Fan

def orderedShell (h : Bool) (d : ℕ) :=
  (univ : Finset (I × I)).filter fun z => D h z.1 z.2 = d

/- Directed pairs in the twelve-point star. -/
set_option maxRecDepth 8192 in
lemma shell_counts : ∀ h, (orderedShell h 9).card = 48 ∧ (orderedShell h 18).card = 24 ∧
    (orderedShell h 24).card = (if h then 6 else 0) ∧
    (orderedShell h 27).card = (if h then 36 else 48) ∧
    (orderedShell h 33).card + (orderedShell h 36).card = (if h then 18 else 12) := by
  decide +kernel

end Mie
