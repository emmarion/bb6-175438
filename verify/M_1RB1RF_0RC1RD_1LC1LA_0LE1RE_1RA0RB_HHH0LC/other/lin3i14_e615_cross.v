From BusyCoq Require Individual62 TM.
From L3 Require lin3e203_ret lin3e221_loop lin3e223_place lin3e224_rear lin3e233_mark lin3e279_rows lin3e366_train lin3e394_rows lin3e476_step lin3e526_path lin3e529_join lin3e540_touch lin3e582_flow lin3e582_path lin3e582_step lin3e599_cross lin3e615_cross lin3e91_chain lin3i14_e476_step lin3i14_e602_drive lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e476_step lin3i14_e476_step lin3e540_touch lin3e233_mark lin3e366_train lin3e224_rear lin3e394_rows lin3e526_path lin3e91_chain lin3e599_cross lin3e582_path lin3e582_step.
Import ListNotations.
From L3 Require Import lin3e279_rows lin3e203_ret.
Local Open Scope nat_scope.
Local Opaque bigToken carryData lin3e281_clear.cleared lin3e41_tow.zoneT lin3e525_bridge.freeAt.
From L3 Require Import lin3e529_join lin3e582_flow lin3i14_e602_drive lin3e615_cross.
Local Open Scope nat_scope.
Local Opaque lin3e615_edit.paidRows newRows.
Local Opaque power lin3e93_sweep.p4 shortPath crossed_rows lin3e227_relay.balanceAt.
Definition delivered n bare j Q p e f w c :=
 let k:=level n in let r:=atDate k Q in
 exists d ds row ss u x,
 shortPath d ds row ss r /\ scales3 (child_size (d::ds)) (p-2) /\
 e=sizeD (child_size (d::ds)) (p-2) /\ w=newRows (d::ds) (row::ss) r p /\
 carryData k (20+8*Q+8) (S (S (3+2*Q))) u x /\
 crossed_rows (d::ds) (row::ss) r u x (freeLeft n (Fb1R (S n)) Q) p f (right_at bare j) c.
Lemma forward_plan n bare j f Q p z e w c :
 let k:=level n in p+3<=reserve_at bare j ->
 measured n (Fb1R (S n)) bare j f Q true p z c ->
 routeAt (upperP k) (atDate k Q) true p z false e w ->
 (power p<=Z.of_nat f)%Z /\ exists dst,c -[tm]->+ dst /\ delivered n bare j Q p e f w dst.
Proof.
 intros k P (Money & R & Eq & F) V.
 destruct (open_plan _ _ _ _ _ _ V) as (d & ds & row & ss & H & H0 & H1 & Z0 & E & W).
 rewrite Z0 in F. unfold atDate in H0.
 destruct (path_stop n _ R Q d ds row ss c H H0 F) as (mid & Path & u & x & C & Stop).
 pose proof (cross_budget _ _ _ P Money) as Paid.
 destruct (rows_cross _ _ _ _ _ _ _ _ _ _ _ H1 Paid Eq Stop) as (s & Run & Rows).
 split;[exact Paid|]. exists s. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 exists d,ds,row,ss,u,x.
 exact (conj H0 (conj H1 (conj E (conj W (conj C Rows))))).
Qed.
