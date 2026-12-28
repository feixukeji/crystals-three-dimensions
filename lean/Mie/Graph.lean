import Mie.Marks
import Ground.Complete

/-! Reuse the exact grid in Ground.Complete. Only the real-to-grid
map and the conclusion differ from Ground.Grid. -/
noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E)
open Ground.Star Finset
namespace Mie.Star
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {V : Finset E} {p a b c d : E} {x y : E → ℝ}

structure Approx (h : Bool) (v : I → E) : Prop where
  unit : ∀ i, ⟪v i,v i⟫ = 1
  edge : ∀ i j, D h i j = 9 → Close ⟪v i,v j⟫
  far : ∀ i j, 9 < D h i j → ⟪v i,v j⟫ ≤ 0.20624

def Layout (V : Finset E) (p : E) (x y : E → ℝ) (w : Box × Box)
    (f : Fin 7 → Box) (v : I → E) : Prop :=
  w ∈ windows ∧ (∀ i, Belt (f i)) ∧ Set.range v = (V : Set E) ∧
    ∀ i, Mark V p x y (v i) (board w f i)

lemma layout (s : Polar V p x y) (un : Ground.Star.Unit V) (gap : GapOK V) (hp : p ∈ V)
    (card : V.card = 12) (eq : adj V p = {a,b,c,d})
    (order : y a < y b ∧ y b < y c ∧ y c < y d)
    (ya : y a = 0) (yb : Thin (y b)) (f : Fits (y c) (y d)) :
    ∃ w g v, Layout V p x y w g v := by
  have la : a ∈ adj V p := by simp [eq]
  have lb : b ∈ adj V p := by simp [eq]
  have lc : c ∈ adj V p := by simp [eq]
  have ld : d ∈ adj V p := by simp [eq]
  have np : p ∉ adj V p := by norm_num [adj,Close,real_inner_self_eq_norm_sq,un _ hp]
  let T := insert p (adj V p)
  have sub : T ⊆ V := insert_subset hp (filter_subset _ _)
  have ct : T.card = 5 := by
    unfold T; rw [card_insert_of_notMem np,eq]
    obtain ⟨e,h,k⟩ := order
    have n1 : a ≠ b := fun z => e.ne (congrArg y z)
    have n2 : a ≠ c := fun z => (e.trans h).ne (congrArg y z)
    have n3 : a ≠ d := fun z => ((e.trans h).trans k).ne (congrArg y z)
    have n4 : b ≠ c := fun z => h.ne (congrArg y z)
    have n5 : b ≠ d := fun z => (h.trans k).ne (congrArg y z)
    have n6 : c ≠ d := fun z => k.ne (congrArg y z)
    simp [n1,n2,n3,n4,n5,n6]
  have size : (V \ T).card = 7 := by rw [card_sdiff_of_subset sub,ct,card]
  let e := (equivFinOfCardEq size).symm
  let u := fun i => (e i).val
  have cover (i) : ∃ b, Belt b ∧ Mark V p x y (u i) b := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp (e i).property
    have nn : u i ≠ p := fun t => hn (mem_insert.mpr (Or.inl t))
    have hh : ⟪p,u i⟫ ≤ 0.20624 :=
      (gap _ hp _ h nn.symm).resolve_left fun t =>
        hn (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨h,t⟩)))
    obtain ⟨m,hm,g,r⟩ := belt_cover (s.low _ h) (other_pos s h hh) (s.west _ h) (s.east _ h)
    have width : 100 ≤ m.w := by
      rcases hm with ⟨i,j,rfl,_⟩|rfl|rfl <;> norm_num [cell]
    exact ⟨_,hm,g,Or.inr (Or.inr ⟨width,r⟩)⟩
  choose g hg rg using cover
  obtain ⟨w,hw,hc,hd⟩ := f
  have recL {v : E} (h : v ∈ adj V p) {i : Box} (m : valid i) (ax : i.x = 12000) (r : Inside i 12000 (y v)) :
      Mark V p x y v i := by
    exact ⟨m,.inr (.inl ⟨h,ax,r⟩)⟩
  have r0 : Mark V p x y p pole := ⟨by norm_num [valid,pole,mid],.inl ⟨rfl,rfl⟩⟩
  have r1 := recL la (i := az 0 0) (by norm_num [valid,mid,az]) rfl
    (by norm_num [Inside,az,ya])
  have r2 := recL lb (i := az 7052 1) (by norm_num [valid,mid,az]) rfl (by
    unfold Thin at yb
    norm_num [Inside,az]; constructor <;> linarith)
  have wx : ∀ z ∈ windows, z.1.x = 12000 ∧ z.2.x = 12000 := by decide +kernel
  have r3 := recL lc (windows_valid w hw).1 (wx w hw).1 hc
  have r4 := recL ld (windows_valid w hw).2 (wx w hw).2 hd
  refine ⟨w,g,row p a b c d u,hw,hg,?_,?_⟩
  · have rng : Set.range u = ↑(V \ T) := by
      ext v
      constructor
      · rintro ⟨i,rfl⟩; exact (e i).property
      · intro h
        exact ⟨e.symm ⟨v,h⟩,congrArg Subtype.val (e.apply_symm_apply ⟨v,h⟩)⟩
    have bnd : (V : Set E) = ↑(V \ T) ∪ ↑T := by rw [← coe_union,sdiff_union_of_subset sub]
    rw [bnd,← rng]
    rw [row_range]; simp [T,eq]
  · intro i
    fin_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact rg 0
    · exact rg 1
    · exact rg 2
    · exact rg 3
    · exact rg 4
    · exact rg 5
    · exact rg 6

theorem classify_directions (cert : Grid) (card : V.card = 12) (un : Ground.Star.Unit V) (gap : GapOK V) :
    ∃ (h : Bool) (v : I → E), Set.range v = (V : Set E) ∧ Approx h v := by
  obtain ⟨p,hp,x,_,_,_,_,_,q⟩ := find_four un gap card
  obtain ⟨i,j,k,l,⟨y,a,b,c,d,g,ya,yb,yc,yd,_⟩,n,f⟩ := q.select
  obtain ⟨w,m,v,hw,hm,hv,recV⟩ := layout g.polar un gap hp card g.eq g.ord ya
    (by rw [yb]; exact n) (by rw [yc,yd]; exact f)
  have mem (i) : v i ∈ V := by rw [← mem_coe,hv.symm]; exact ⟨_,rfl⟩
  have inj : Function.Injective v := by
    rw [← Set.injOn_univ,← coe_univ,← card_image_iff]
    have e : univ.image v = V := coe_injective (by rw [coe_image,coe_univ,Set.image_univ,hv])
    simp [e,card,I]
  have key (i j) (e : i ≠ j) :=
    mark_pair g.polar un hp (mem i) (mem j) (recV i) (recV j) (inj.ne e)
  have pair (i j) (e : i ≠ j) := gap _ (mem i) _ (mem j) (inj.ne e)
  obtain ⟨h,r,t⟩ := cert w hw m hm (by
    intro i j e
    exact Or.imp (key i j e).1 (key i j e).2 (pair i j e))
  have diag : ∀ h i, D h i i = 0 := by decide +kernel
  refine ⟨h,v ∘ r,by rw [Set.range_comp,r.surjective.range_eq,Set.image_univ,hv],?_,?_,?_⟩
  · intro i
    rw [real_inner_self_eq_norm_sq,Function.comp_apply,un _ (mem _),one_pow]
  · intro i j d
    have e : i ≠ j := by rintro rfl; rw [diag] at d; contradiction
    have a := r.injective.ne e
    exact (pair _ _ a).resolve_right fun he => (t i j e).1 d ((key _ _ a).2 he)
  · intro i j d
    have e : i ≠ j := by rintro rfl; rw [diag] at d; omega
    have a := r.injective.ne e
    exact (pair _ _ a).resolve_left fun he =>
      (t i j e).2 d ((key _ _ a).1 he)

theorem fuzzy_grid (card : V.card = 12) (un : Ground.Star.Unit V) (gap : GapOK V) :
    ∃ (h : Bool) (v : I → E), Set.range v = (V : Set E) ∧ Approx h v :=
  classify_directions grid card un gap
end Mie.Star
