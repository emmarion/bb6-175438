From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3w_wipe lin3d31_child lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e196_born lin3c3_marker lin3c9_glue lin3e197_span lin3e204_room lin3e204_end lin3e205_pair lin3e208_token lin3e203_ret lin3e209_supply lin3e209_drop lin3e212_bill lin3e212_upper lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition bounded_returned m (irr:bool) s L x y R :=
 let ka:=S m+2 in let i:=if irr then 1 else 0 in
 exists u c v, (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z /\
 birth_cost (P0K ka) c /\ c<=4 /\ (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z /\
 s -[tm]->+ lin3w_wipe.CHr (residual m irr L) [2;v] [Tp]
  (end_train (tsize (P0K ka)) (afterV ka i x y u c) (mk6 *> R)).
Theorem bounded_stack m (irr:bool) s L x y R X n h b K c Z j :
 let ka:=S m+2 in let i:=if irr then 1 else 0 in
 4<=ka -> opening_result ka i X n h b K c x Z j -> far_enough ka y ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 s -[tm]->+ resume (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr-2))))
    (c7toks (keyE h) b++K) (3+n) x y R ->
 bounded_returned m irr s L x y R.
Proof.
 intros ka i H O Y YP A.
 assert (J:S (S (S i))<=i0K ka) by (unfold i,i0K;pose proof (Nat.div_le_mono 4 ka 2 ltac:(lia) H) as M;change (4/2) with 2 in M;destruct irr;lia).
 pose proof O as ((_ & _ & C & _) & D & _).
 destruct (room ka i c x ltac:(lia) ltac:(lia) C D) as (_ & _ & V & _).
 destruct (return_bound ka i X n h b K c x Z j y ltac:(lia) ltac:(lia) O Y
   (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr-2)))) R) as (u & B & U & T).
 destruct (metered ka _ u ltac:(lia) J (conj U B)) as (d & Q & k & M & F & Sx & E & N0 & P).
 destruct (bounded_drop ka i x y u d Q k ltac:(lia) J V YP (conj U B) F Sx E N0 (residual m irr L) R)
   as (v & RepW & ZT).
 exists u,d,v. split;[exact (conj U B)|]. split;[exact M|]. split;[exact F|]. split;[exact RepW|].
 eapply progress_evstep_trans;[|exact ZT].
 eapply progress_trans;[eapply progress_evstep_trans;[exact A|exact T]|].
 unfold dead. unfold ka,i. rewrite (lin3e205_pair.next m irr). apply P.
Qed.
From L3 Require Import lin3e197_span lin3c9_glue lin3e203_ret lin3e204_end lin3e209_supply.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
