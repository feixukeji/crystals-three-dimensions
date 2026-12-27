import Ground.Belt
import Ground.StarRigid

noncomputable section
open Finset Real
open scoped RealInnerProductSpace Classical
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def pole : Box := ⟨18000,0,0,0⟩
def row {α : Type} (p a b c d : α) (f : Fin 7 → α) : I → α :=
  ![p,a,b,c,d,f 0,f 1,f 2,f 3,f 4,f 5,f 6]

def board (w : Box × Box) (f : Fin 7 → Box) : I → Box :=
  row pole (az 0 0) (az 7052 1) w.1 w.2 f

def short (a b : Box) : Prop :=
  lower a b ≤ 500000000000000000000000 ∧ 500000000000000000000000 ≤ upper a b
def long (a b : Box) : Prop := lower a b ≤ 206200000000000000000000
def matchGraph (b : I → Box) (h : Bool) (e : Equiv.Perm I) : Prop :=
  ∀ i j, i ≠ j →
    (D h i j = 9 → ¬long (b (e i)) (b (e j))) ∧
    (9 < D h i j → ¬short (b (e i)) (b (e j)))

/-- Only finite boxes, integer operations and permutations. -/
def Grid : Prop := ∀ w ∈ windows, ∀ f : Fin 7 → Box, (∀ i, Belt (f i)) →
  (∀ i j, i ≠ j → short (board w f i) (board w f j) ∨ long (board w f i) (board w f j)) →
  ∃ h e, matchGraph (board w f) h e

def Records (p : E) (x y : E → ℝ) (v : E) (b : Box) : Prop :=
    (v = p ∧ b = pole) ∨
    (v ≠ p ∧ valid b ∧ Inside b (x v) (y v))

variable {V : Finset E} {p a b c d : E} {x y : E → ℝ}

lemma Polar.north (s : Polar V p x y) (un : Unit V) (hp : p ∈ V) : x p = 18000 := by
  have h := s.level _ hp
  rw [real_inner_self_eq_norm_sq,un _ hp] at h
  apply le_antisymm (s.top _ hp)
  by_contra! e
  have g := c_cos (s.low _ hp) (le_refl _) e
  rw [C,rad_half,cos_pi] at g
  linarith

lemma rec_bound (s : Polar V p x y) (un : Unit V) (hp : p ∈ V)
    {u v : E} {i j : Box} (hu : u ∈ V) (hv : v ∈ V)
    (ru : Records p x y u i) (rv : Records p x y v j) (ne : u ≠ v) :
    value (lower i j) ≤ ⟪u,v⟫ ∧ ⟪u,v⟫ ≤ value (upper i j) := by
  have l : valid pole := by norm_num [valid,pole,mid]
  have h : Inside pole (x p) 0 := by rw [s.north un hp]; norm_num [Inside,pole]
  have z : S (x p) = 0 := by rw [s.north un hp,S,rad_half,sin_pi]
  rw [s.dot _ hu _ hv]
  rcases ru with ⟨rfl,rfl⟩|⟨_,g,f⟩ <;> rcases rv with ⟨rfl,rfl⟩|⟨_,r,t⟩
  · contradiction
  · simpa only [sph,z,zero_mul] using enclose l r h t le_rfl (s.west _ hv)
      (by norm_num) (s.east _ hv).le
  · simpa only [sph,z,mul_zero,zero_mul] using enclose g l f h (s.west _ hu)
      le_rfl (s.east _ hu).le (by norm_num)
  · exact enclose g r f t (s.west _ hu) (s.west _ hv) (s.east _ hu).le (s.east _ hv).le

def RecordSet (V : Finset E) (p : E) (x y : E → ℝ) (w : Box × Box)
    (f : Fin 7 → Box) (v : I → E) : Prop :=
  w ∈ windows ∧ (∀ i, Belt (f i)) ∧ Set.range v = (V : Set E) ∧
    ∀ i, Records p x y (v i) (board w f i)

lemma row_range (p a b c d : E) (u : Fin 7 → E) :
    Set.range (row p a b c d u) = Set.range u ∪ {p,a,b,c,d} := by
  ext z
  simp [Set.mem_range,row,I,Fin.exists_fin_succ,eq_comm]
  simp only [or_assoc,or_left_comm,or_comm]
  grind

lemma recordSet (s : Polar V p x y) (un : Unit V) (gap : Gap V) (hp : p ∈ V)
    (card : V.card = 12) (eq : links V p = {a,b,c,d})
    (order : y a < y b ∧ y b < y c ∧ y c < y d)
    (ya : y a = 0) (yb : Narrow (y b)) (f : Fits (y c) (y d)) :
    ∃ w g v, RecordSet V p x y w g v := by
  have la : a ∈ links V p := by simp [eq]
  have lb : b ∈ links V p := by simp [eq]
  have lc : c ∈ links V p := by simp [eq]
  have ld : d ∈ links V p := by simp [eq]
  have np : p ∉ links V p := by simp [links,real_inner_self_eq_norm_sq,un _ hp]
  let T := insert p (links V p)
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
  have cover (i) : ∃ b, Belt b ∧ Records p x y (u i) b := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp (e i).property
    have nn : u i ≠ p := fun t => hn (mem_insert.mpr (Or.inl t))
    have hh : ⟪p,u i⟫ ≤ 0.2062 :=
      (gap _ hp _ h nn.symm).resolve_left fun t =>
        hn (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨h,t⟩)))
    obtain ⟨m,hm,g,r⟩ := belt_cover (s.low _ h) (s.other h hh) (s.west _ h) (s.east _ h)
    exact ⟨_,hm,Or.inr ⟨nn,g,r⟩⟩
  choose g hg rg using cover
  obtain ⟨w,hw,hc,hd⟩ := f
  have recL {v : E} (h : v ∈ links V p) {i} (m : valid i) (r : Inside i 12000 (y v)) :
      Records p x y v i := Or.inr ⟨fun t => np (t ▸ h),m,by rw [s.contact h]; exact r⟩
  have r0 : Records p x y p pole := Or.inl ⟨rfl,rfl⟩
  have r1 := recL la (i := az 0 0) (by norm_num [valid,mid,az])
    (by norm_num [Inside,az,ya])
  have r2 := recL lb (i := az 7052 1) (by norm_num [valid,mid,az]) (by
    unfold Narrow at yb
    norm_num [Inside,az]; constructor <;> linarith)
  have r3 := recL lc (windows_valid w hw).1 hc
  have r4 := recL ld (windows_valid w hw).2 hd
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

lemma bound_short {i j} {t : ℝ} (lo : value (lower i j) ≤ t) (hi : t ≤ value (upper i j))
    (e : t=1/2) : short i j := by
  unfold value at *
  have h : (lower i j:ℝ) ≤ 500000000000000000000000 ∧
      (500000000000000000000000:ℝ) ≤ upper i j := by constructor <;> linarith
  exact_mod_cast h

lemma bound_long {i j} {t : ℝ} (lo : value (lower i j) ≤ t)
    (e : t ≤ 0.2062) : long i j := by
  unfold value at lo
  exact_mod_cast (show (lower i j:ℝ) ≤ 206200000000000000000000 by linarith)

theorem classify (cert : Grid) (card : V.card = 12) (un : Unit V) (gap : Gap V) :
    ∃ (h : Bool) (v : I → E), Set.range v = (V : Set E) ∧ Realizes h v := by
  obtain ⟨p,hp,x,_,_,_,_,_,q⟩ := quad un gap card
  obtain ⟨i,j,k,l,⟨y,a,b,c,d,g,ya,yb,yc,yd,_⟩,n,f⟩ := q.choose
  obtain ⟨w,m,v,hw,hm,hv,recV⟩ := recordSet g.polar un gap hp card g.eq g.ord ya
    (by rw [yb]; exact n) (by rw [yc,yd]; exact f)
  have mem (i) : v i ∈ V := by rw [← mem_coe,hv.symm]; exact ⟨_,rfl⟩
  have inj : Function.Injective v := by
    rw [← Set.injOn_univ,← coe_univ,← card_image_iff]
    have e : univ.image v = V := coe_injective (by rw [coe_image,coe_univ,Set.image_univ,hv])
    simp [e,card,I]
  have key (i j) (e : i ≠ j) :=
    rec_bound g.polar un hp (mem i) (mem j) (recV i) (recV j) (inj.ne e)
  have pair (i j) (e : i ≠ j) := gap _ (mem i) _ (mem j) (inj.ne e)
  obtain ⟨h,r,t⟩ := cert w hw m hm (by
    intro i j e
    exact (pair i j e).imp (bound_short (key i j e).1 (key i j e).2) (bound_long (key i j e).1))
  have diag : ∀ h i, D h i i = 0 := by decide +kernel
  refine ⟨h,v ∘ r,by rw [Set.range_comp,r.surjective.range_eq,Set.image_univ,hv],?_,?_,?_⟩
  · intro i
    rw [real_inner_self_eq_norm_sq,Function.comp_apply,un _ (mem _),one_pow]
  · intro i j d
    have e : i ≠ j := by rintro rfl; rw [diag] at d; contradiction
    have a := r.injective.ne e
    exact (pair _ _ a).resolve_right fun he => (t i j e).1 d (bound_long (key _ _ a).1 he)
  · intro i j d
    have e : i ≠ j := by rintro rfl; rw [diag] at d; omega
    have a := r.injective.ne e
    exact (pair _ _ a).resolve_left fun he =>
      (t i j e).2 d (bound_short (key _ _ a).1 (key _ _ a).2 he)

theorem stars_of_grid (cert : Grid) : Stars := by
  intro V c u d
  obtain ⟨h,v,e,r⟩ := classify cert c u (inner_gap V u d)
  rw [← e]
  exact rigid r
end Ground.Star
