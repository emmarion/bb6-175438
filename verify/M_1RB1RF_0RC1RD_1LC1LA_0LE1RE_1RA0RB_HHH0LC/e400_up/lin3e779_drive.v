From BusyCoq Require Helper TM.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e203_ret lin3e20_zone lin3e221_loop lin3e223_place lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3e476_step lin3e521_scale lin3e526_path lin3e539_limit lin3e539_unwind lin3e540_touch lin3e9_inv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 reward.
From L3 Require Import lin3e602_drive lin3e691_cross lin3e213_train lin3e582_flow lin3e691_drive lin3e93_sweep.
Local Open Scope nat_scope.
Definition exactDrive n Fb Q p e bare u f w dst :=
 exists ds ss Bs C x v, let h:=lin3e306_descend.left_gap C v in
 let V:=endValue (PEof C) p (lin3e306_gap.deficit C x h) in
 let M:=contact_mass C x h+trainMass p+(10+f) in
 w=refill ds ss (atDate (level n) Q) (Z.to_nat (reward C p x v)) /\
 spacing C p /\ dbHeight C p=e /\ contact_info C x v /\
 keep n Q ds ss Bs /\ (p4 e<=V<=p4 (S e))%Z /\
 exposed e (V-Z.of_nat f) M (ls (freeLeft n Fb Q) (btoks Bs)) (right_at bare u) dst.
Theorem run_exact n Fb Q p e w t c bare j f :
 p+3<=reserve_at bare j ->
 measured n Fb bare j f Q false p w c ->
 routeAt (upperP (level n)) (atDate (level n) Q) false p w true e t ->
 exists dst,c -[tm]->+ dst /\ exactDrive n Fb Q p e bare j f t dst.
Proof.
 intros Budget (Money & R & Eq & F) D.
 inversion D as [| |ds ss C x v p0 D0 Space];subst.
 set (ka:=level n) in *.
 change (mk6 *> end_train p f (right_at bare j)=den R 0inf) in Eq.
 destruct (free_up _ _ _ _ _ _ F) as (s & m & Y0 & Data & A & B & ->).
 destruct (D0 s m Y0 A B (freeLeft n Fb Q) R) as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 pose proof Space as (L & U).
 set (h:=lin3e306_descend.left_gap C v).
 destruct (expose_train (PEof C) p (lin3e306_gap.deficit C x h) (contact_mass C x h)
   (ls (freeLeft n Fb Q) (btoks Bs)) f (right_at bare j) L ltac:(clear - U;lia)
   Band Ready (drive_funds _ _ _ Budget Money)) as (Bounds & dst & Run & Stop).
 rewrite Eq in Run. unfold contact_at in E. unfold h in Run. rewrite <-E in Run.
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Move Run)|].
 exists ds,ss,Bs,C,x,v. split;[reflexivity|].
 refine (conj Space (conj eq_refl (conj (conj Band Ready) (conj _ (conj Bounds Stop))))).
 exists s,m. exact (conj Data (conj Ge Gap)).
Qed.
