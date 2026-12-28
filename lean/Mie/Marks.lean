import Mie.Head

noncomputable section
open scoped RealInnerProductSpace Classical
open Ground (E)
open Ground.Star Finset Real
namespace Mie.Star
set_option maxHeartbeats 900000
variable {V : Finset E} {p u v : E} {x y : E → ℝ} {a b : Box}

def Mark (V : Finset E) (p : E) (x y : E → ℝ) (u : E) (a : Box) : Prop :=
  valid a ∧ ((u = p ∧ a = pole) ∨
    (u ∈ adj V p ∧ a.x = 12000 ∧ Inside a 12000 (y u)) ∨
    (100 ≤ a.w ∧ Inside a (x u) (y u)))

lemma Mark.values (s : Polar V p x y) (un : Ground.Star.Unit V) (hp : p ∈ V)
    (hu : u ∈ V) (m : Mark V p x y u a) :
    ∃ r t, Inside a r t ∧ 0 ≤ t ∧ t ≤ 36000 ∧ (t = y u ∨ S (x u) = 0) ∧
      |C (x u) - C r| ≤ 0.00001 ∧ |S (x u) - S r| ≤ 0.00001 := by
  rcases m.2 with ⟨rfl,rfl⟩ | ⟨hl,_,hi⟩ | ⟨_,hi⟩
  · refine ⟨x u,0,?_,le_rfl,by norm_num,Or.inr ?_,by norm_num,by norm_num⟩
    · rw [s.north un hu]; norm_num [Inside,pole]
    · rw [s.north un hu,S,rad_half,sin_pi]
  · obtain ⟨l,h,f,g,_⟩ := latitude s hl
    have ht := sin_link
    have hz := spos (by norm_num : (0:ℝ) ≤ 12000) (by norm_num)
    have le : 0.86602 ≤ S 12000 := by nlinarith
    have ge : S 12000 ≤ 0.86603 := by nlinarith
    refine ⟨_,_,hi,s.west _ hu,(s.east _ hu).le,.inl rfl,?_,?_⟩
    · rw [cos_link,abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  · exact ⟨_,_,hi,s.west _ hu,(s.east _ hu).le,.inl rfl,by norm_num,by norm_num⟩

private lemma products {x y z w : ℝ} (h : |x-z| ≤ 0.00001) (k : |y-w| ≤ 0.00001)
    (hx : |x| ≤ 1) (hw : |w| ≤ 1) : |x*y-z*w| ≤ 0.00002 := by
  rw [show x*y-z*w = x*(y-w)+(x-z)*w by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul hx k (abs_nonneg _) (by norm_num),
    mul_le_mul h hw (abs_nonneg _) (by norm_num)]

lemma wide_pair (s : Polar V p x y) (un : Ground.Star.Unit V) (hp : p ∈ V)
    (hu : u ∈ V) (hv : v ∈ V) (ma : Mark V p x y u a) (mb : Mark V p x y v b)
    (hw : 100 ≤ a.w ∨ 100 ≤ b.w) : Accept a b ⟪u,v⟫ := by
  obtain ⟨r,t,ia,tl,th,ta,ca,sa⟩ := ma.values s un hp hu
  obtain ⟨z,w,ib,wl,wh,wb,cb,sb⟩ := mb.values s un hp hv
  have k := reserve ma.1 mb.1 ia ib tl wl th wh hw
  have hc := products ca cb (abs_cos_le_one _) (abs_cos_le_one _)
  have hs := products sa sb (abs_sin_le_one _) (abs_sin_le_one _)
  have hd := mul_le_mul hs (abs_cos_le_one (rad (t-w))) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← C] at hd
  have e : S (x u)*S (x v)*C (y u-y v) = S (x u)*S (x v)*C (t-w) := by
    rcases ta with e|e <;> rcases wb with f|f <;> simp [e,f]
  have dot := s.dot _ hu _ hv
  unfold sph at k dot
  rw [e] at dot
  rw [abs_le] at hd hc
  constructor
  · rintro ⟨hl,hh⟩
    exact bound_short (t := 1/2) (by linarith only [hl,hh,hc,hd,k,dot])
      (by linarith only [hl,hh,hc,hd,k,dot]) rfl
  · intro hl
    exact bound_long (t := 0.2062) (by linarith only [hl,hc,hd,k,dot]) le_rfl

theorem mark_pair (s : Polar V p x y) (un : Ground.Star.Unit V) (hp : p ∈ V)
    (hu : u ∈ V) (hv : v ∈ V) (ma : Mark V p x y u a) (mb : Mark V p x y v b)
    (ne : u ≠ v) : Accept a b ⟪u,v⟫ := by
  by_cases hw : 100 ≤ a.w ∨ 100 ≤ b.w
  · exact wide_pair s un hp hu hv ma mb hw
  have ha := ma.1
  have hb := mb.1
  rcases ma.2 with ⟨rfl,rfl⟩ | ⟨h,ax,i⟩ | ⟨h,_⟩ <;>
    rcases mb.2 with ⟨e,rfl⟩ | ⟨k,bx,j⟩ | ⟨k,_⟩
  · exact (ne e.symm).elim
  · exact pole_pair ha hb (mem_filter.mp k).2 (.inl ⟨rfl,bx⟩)
  · exact (hw (.inr k)).elim
  · rw [e,real_inner_comm]
    exact pole_pair ha hb (mem_filter.mp h).2 (.inr ⟨ax,rfl⟩)
  · exact link_pair s h k ha hb i j ax bx
  · exact (hw (.inr k)).elim
  all_goals exact (hw (.inl h)).elim

end Mie.Star
