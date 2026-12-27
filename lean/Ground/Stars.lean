import Ground.Loss
import Ground.Lattice
noncomputable section
open scoped Classical
open Filter Topology
namespace Ground
set_option linter.all false
set_option maxHeartbeats 800000

open Finset
variable {X : Set E} {x y : E}

lemma gap (H : L12) (hp : Packing X) (ht : Twelve X) (hx : x ∈ X) (hy : y ∈ X)
    (hn : x ≠ y) : dist x y = 1 ∨ 1.26 ≤ dist x y := by
  obtain ⟨F,hc,he⟩ := ht x hx
  have hm (z) : z ∈ F ↔ z ∈ X ∧ dist x z = 1 := by
    rw [← mem_coe, he]; rfl
  by_contra! h
  have b := weighted H x zero_lt_one (insert y F)
    (hp.mono (by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hy
      · exact ((hm z).mp hz).1))
    (by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨hp hx hy hn,by linarith⟩
      · rw [((hm z).mp hz).2]; norm_num)
  rw [sum_insert (fun hy' => h.1 ((hm _).mp hy').2),
    sum_congr (s₂ := F) (g := fun _ => (1.26:ℝ)*1-1) rfl
      (fun z hz => by rw [((hm z).mp hz).2]),sum_const,hc] at b
  norm_num at b
  linarith

def Contacts (X : Set E) (x : E) := {v : E | x+v ∈ X ∧ ‖v‖ = 1}

def Cubic (X : Set E) := ∀ x ∈ X, ∃ Q : Rotation, Contacts X x = Q '' FCCStar

def Classified (X : Set E) := ∀ x ∈ X, ∃ Q : Rotation,
    Contacts X x = Q '' FCCStar ∨ Contacts X x = Q '' HCPStar

lemma classified (H : L12) (S' : Stars) (hp : Packing X) (ht : Twelve X) :
    Classified X := by
  intro x hx
  obtain ⟨F,hc,he⟩ := ht x hx
  let V := F.image (fun y => y-x)
  have hv : (V : Set E) = Contacts X x := by
    ext u
    simp only [V,Contacts,mem_coe,mem_image,Set.mem_setOf_eq]
    constructor
    · rintro ⟨y,hy,rfl⟩
      change y ∈ (F : Set E) at hy
      rw [he] at hy
      exact ⟨by simpa using hy.1,by rw [← dist_eq_norm_sub,dist_comm]; exact hy.2⟩
    · rintro ⟨hy,hn⟩
      refine ⟨x+u,?_,by simp⟩
      rw [← mem_coe,he]
      exact ⟨hy,by simpa [dist_eq_norm_sub] using hn⟩
  rw [← hv]
  exact S' V
    ((card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)).trans hc)
    (by intro v h; exact (show v ∈ Contacts X x by rw [← hv]; exact h).2)
    (by
      rw [hv]
      intro u hu v h' hn
      simpa using gap H hp ht hu.1 h'.1 (fun e => hn (add_left_cancel e)))

lemma cubic (H : L12) (S' : Stars) (hp : Packing X) (ht : Twelve X)
    (hb : ∀ x ∈ X, ∀ y ∈ X, dist x y ^ 2 ≠ 8/3) : Cubic X := by
  intro x hx
  obtain ⟨Q, e|e⟩ := classified H S' hp ht x hx
  · exact ⟨Q,e⟩
  · have m (v : E) (h : v ∈ HCPStar) : x + Q v ∈ X := by
      have c : Q v ∈ Contacts X x := by rw [e]; exact ⟨_,h,rfl⟩
      exact c.1
    exfalso
    apply hb _ (m (vec 0 0 1) (by simp [HCPStar])) _
      (m (vec (2/3) (2/3) (-1)) (by simp [HCPStar]))
    rw [dist_add_left,Q.isometry.dist_eq,dist_eq_norm_sub,vec_sub,vec_sq]
    norm_num

lemma Cubic.diff (c : Cubic X) (hx : x ∈ X) {u v : E}
    (hu : x+u ∈ X) (hv : x+v ∈ X) (nu : ‖u‖ = 1) (nv : ‖v‖ = 1)
    (d : ‖u-v‖ = 1) : x+(u-v) ∈ X := by
  obtain ⟨Q,e⟩ := c x hx
  have mu : u ∈ Contacts X x := ⟨hu,nu⟩
  have mv : v ∈ Contacts X x := ⟨hv,nv⟩
  rw [e] at mu mv
  obtain ⟨a,ha,rfl⟩ := mu
  obtain ⟨b,hb,rfl⟩ := mv
  have m : Q a-Q b ∈ Contacts X x := by
    rw [e,← map_sub]
    rw [← map_sub,Q.norm_map] at d
    exact ⟨_,⟨Λ_sub ha.1 hb.1,d⟩,rfl⟩
  exact m.1

lemma Cubic.opp (c : Cubic X) (hx : x ∈ X) {u : E}
    (hu : x+u ∈ X) (nu : ‖u‖ = 1) : x+(-u) ∈ X := by
  obtain ⟨Q,e⟩ := c x hx
  have mu : u ∈ Contacts X x := ⟨hu,nu⟩
  rw [e] at mu
  obtain ⟨a,ha,rfl⟩ := mu
  have m : -Q a ∈ Contacts X x := by
    rw [e,← map_neg]
    exact ⟨_,⟨by simpa using Λ_sub zero_Λ ha.1,by rw [norm_neg]; exact ha.2⟩,rfl⟩
  exact m.1

end Ground
