import LICSModes.Evaluation

/-!
Type formation, membership and both equality judgments in the finite
model. This proof is uniform in the context. Availability is a syntactic
restriction on which projections can occur, and no access weakening is
required of a semantic environment.
-/
namespace RSTT.LICS.Finite
open Val Mode
variable {n : Nat} {Γ : Ctx n} {ρ : Env n}

set_option maxHeartbeats 1200000 in
theorem sound {j : Judg n} (d : Derives Γ j) (h : Fits Γ ρ) : Holds ρ j := by
  induction d <;> simp only [Holds]
  case var => exact h _
  case one => rfl
  case star => exact List.mem_cons_self
  case bit => rfl
  case lit b _ => cases b <;> simp [eval]
  case cond _ t u x =>
    have hx := x h
    simp only [Holds,eval,elts_enum,List.mem_cons,List.not_mem_nil,or_false] at hx
    rw [eval,eval_single]
    rcases hx with e | e
    · rw [e,ite_eq_left rfl]
      simpa only [Holds,eval_single,eval] using t h
    · rw [e,ite_eq_right (by decide : bit false ≠ bit true)]
      simpa only [Holds,eval_single,eval] using u h
  case sigma => simp only [eval,sigma,elts_enum]
  case pair _ _ x y =>
    rw [eval,eval,sigma_mem]
    exact ⟨x h,by simpa only [Holds,eval_single,first,second] using y h,rfl⟩
  case fst p =>
    have v := p h
    simp only [Holds,eval] at v
    exact (sigma_mem.mp v).1
  case snd p =>
    have v := p h
    simp only [Holds,eval] at v
    rw [eval_single]
    exact (sigma_mem.mp v).2.1
  case path => simp only [eval,path,elts_enum]
  case refl => exact path_mem.mpr ⟨rfl,rfl⟩
  case ind _ _ _ d _ p =>
    have hp := p h
    simp only [Holds,eval,path_mem] at hp
    rw [eval,eval_double,hp.2,← hp.1]
    simpa only [Holds,eval_double,eval] using d h
  case pi => simp only [eval,pi,elts_enum]
  case lam _ _ v =>
    rw [eval,eval]
    exact table_pi fun x hx => v (h.extend _ hx)
  case ap f x =>
    rw [eval,eval_single]
    have hf := f h
    simp only [Holds,eval] at hf
    exact lookup_pi hf (x h)
  case box => simp only [eval,modal,elts_enum]
  case intro x => exact modal_mem.mpr ⟨_,x h,rfl⟩
  case letMod _ _ v u =>
    have hu := u h
    simp only [Holds,eval,modal_mem] at hu
    obtain ⟨x,hx,e⟩ := hu
    rw [eval,eval_single,← e,unmark]
    simpa only [Holds,eval_branch] using v (h.extend _ hx)
  case eqSymm p => exact Eq.symm (p h)
  case eqTrans p q => exact Eq.trans (p h) (q h)
  case tySymm p => exact Eq.symm (p h)
  case tyTrans p q => exact Eq.trans (p h) (q h)
  case conv x p =>
    have e := p h
    simp only [Holds] at e
    rw [← e]; exact x h
  case eqConv e _ => exact e h
  case tyCong e _ | congr e _ =>
    have he := e h
    simp only [Holds] at he
    rw [eval_single,eval_single,he]
  case piCong a b _ =>
    rw [eval,eval]
    exact pi_congr (a h) (fun x hx => b (h.extend _ hx))
  case sigmaCong a b _ =>
    rw [eval,eval]
    exact sigma_congr (a h) (fun x hx => b (h.extend _ hx))
  case boxCong e =>
    rw [eval,eval]; exact congrArg _ (e h)
  case lamCong _ _ e =>
    rw [eval,eval]; exact table_congr (fun x hx => e (h.extend _ hx))
  case beta _ _ _ x =>
    rw [eval,eval,eval_single]; exact lookup_table _ (x h)
  case eta _ _ f =>
    have hf := f h
    simp only [Holds,eval] at hf
    simp only [eval,eval_weak]
    exact eta_pi hf
  case letBeta => rw [eval,eval,unmark,eval_single]
  case indBeta => rfl
  case fstBeta => rfl
  case sndBeta => rfl
  case pairEta p =>
    have v := p h
    simp only [Holds,eval] at v
    exact (sigma_mem.mp v).2.2
  case condTrue => rfl
  case condFalse => rfl
  case modPath _ _ _ p =>
    have hp := p h
    simp only [Holds,eval,path_mem,mark.injEq,true_and] at hp
    exact modal_mem.mpr ⟨nil,path_mem.mpr ⟨hp.1,rfl⟩,rfl⟩
  case unmodPath _ _ _ p =>
    have hp := p h
    simp only [Holds,eval,modal_mem,path_mem] at hp
    obtain ⟨_,⟨e,_⟩,_⟩ := hp
    simp only [eval,path_mem,e,and_self]
  case sect _ _ _ p =>
    have hp := p h
    simp only [Holds,eval,path_mem] at hp
    exact path_mem.mpr ⟨hp.2.symm,rfl⟩
  case retr _ _ _ p =>
    have hp := p h
    simp only [Holds,eval,modal_mem,path_mem] at hp
    obtain ⟨_,⟨_,rfl⟩,e⟩ := hp
    exact path_mem.mpr ⟨e,rfl⟩
  case modBeta => rfl

end RSTT.LICS.Finite
