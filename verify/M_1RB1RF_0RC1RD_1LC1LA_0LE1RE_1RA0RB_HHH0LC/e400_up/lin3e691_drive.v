From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3c3_marker lin3e203_ret lin3e20_asc lin3e20_zone lin3e213_train lin3e216_room lin3e221_loop lin3e223_place lin3e224_rear lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3e476_step lin3e521_scale lin3e526_path lin3e532_budget lin3e539_unwind lin3e540_touch lin3e582_flow lin3e602_drive lin3e691_cross lin3e93_sweep lin3e9_inv lin3e9_ret lin3r_round lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e203_ret lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e306_contact lin3e306_descend lin3e306_gap lin3e371_end lin3e476_step lin3e521_scale lin3e526_path lin3e532_budget lin3e539_unwind lin3e540_touch lin3e9_inv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e539_limit.reward.
From L3 Require Import lin3e602_drive lin3e691_cross lin3e224_rear lin3e20_asc lin3e9_ret lin3e213_train lin3e582_flow lin3e93_sweep.
Local Open Scope nat_scope.
Definition keep n Q ds ss Bs :=
 let k:=level n in
 exists s m,carryData k (20+8*Q+8) (S (S (3+2*Q))) s m /\ ge2 Bs /\
 forall y R P, gapsR Bs ([S0]^^(y-2) *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s m-2)) *> denZ P (refill ds ss (atDate k Q) y) R.
Definition atDrive n Fb Q p e bare u f dst :=
 exists ds ss Bs C x v, let h:=lin3e306_descend.left_gap C v in
 let V:=endValue (PEof C) p (lin3e306_gap.deficit C x h) in
 let M:=contact_mass C x h+trainMass p+(10+f) in
 spacing C p /\ dbHeight C p=e /\ contact_info C x v /\
 keep n Q ds ss Bs /\ (p4 e<=V<=p4 (S e))%Z /\
 exposed e (V-Z.of_nat f) M (ls (freeLeft n Fb Q) (btoks Bs)) (right_at bare u) dst.
Lemma drive_funds i p f :
 p+3<=i -> creditAt i p f -> (p4 p<=Z.of_nat f)%Z.
Proof.
 intros A F. unfold creditAt,power in F. rewrite <-p4_eq in F.
 pose proof (compare_p4 _ _ A). pose proof (compare_p4 p (p+3) ltac:(lia)). lia.
Qed.
Theorem run_drive n Fb Q p e w t c bare j f :
 p+3<=reserve_at bare j ->
 measured n Fb bare j f Q false p w c ->
 routeAt (upperP (level n)) (atDate (level n) Q) false p w true e t ->
 exists dst,c -[tm]->+ dst /\ atDrive n Fb Q p e bare j f dst.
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
 exists ds,ss,Bs,C,x,v.
 refine (conj Space (conj eq_refl (conj (conj Band Ready) (conj _ (conj Bounds Stop))))).
 exists s,m. exact (conj Data (conj Ge Gap)).
Qed.
