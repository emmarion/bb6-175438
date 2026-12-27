(* 4 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c2_to_c9_glue c6_to_m1_ucert d0_to_e12_ret e126_to_e402_gate e131_to_e197_turn e196_to_e205_collision
 e197_to_e213_contact e208_to_e371_end e30_to_e40_chk e354_to_e484_width e36_to_e78_old e74_to_e196_spill e82_to_e90_run e84_to_zq_form
 e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e208_bill.
Import lin3r_rules lin3r_round lin3w_wipe lin3e107_cfold lin3e136_gap lin3c3_marker lin3e93_sweep lin3e204_marker lin3e204_body lin3e82_tok.
Theorem parent_bill q I W G y :
 1<=q -> Rep (KE,[0],q,I) W G -> (16*Z.of_nat q+24<=I)%Z ->
 headroom q+12*S q+2<=y -> (0<=gdead (S q) (postI I y))%Z ->
 forall l n r, exists u, (Z.of_nat u = Z.of_nat (n+cl KE [0%nat] W+N.to_nat G)+4*I+3+p4 (S (S q))-4*Z.of_nat q)%Z /\ (p4 (S (S q)) <= Z.of_nat u)%Z /\
 cfgK KE [0] W l n ([S0]^^(N.to_nat G) *> mk6 *> postY y r) -[tm]->*
 lin3w_wipe.CHr l [2;u] [Tp] (restE (S q) (postI I y) r).
Proof.
 intros A H F B D l n r.
 set (g:=y-2-headroom q).
 destruct (vmkC_ok _ _ _ _ _ (mark _ _ F) H l n ([S0]^^g *> mk6 *> r))
   as (T & U & k & M & R & C).
 assert (P:Rep (KE,[0],S q,postI I y) T (N.of_nat (N.to_nat U+g))).
 { destruct M as (NE & L & K & E). split;[exact NE|]. split;[exact L|].
   split;[exact K|]. unfold postI,g;lia. }
 destruct (death_E _ _ _ _ _ ltac:(exact (le_n_S _ _ A)) P
   ltac:(unfold postI,g;unfold headroom in *;lia) ltac:(unfold g;lia) D l k (mk6 *> r)) as (u & Y & Cost).
 cbn [clS] in C. rewrite Nat2N.id in C. exists u. split;[unfold postI,g in *;lia|]. split;[unfold postI,g,headroom in *;lia|]. rewrite post_split by lia.
 rewrite Nat2N.id in R,Y.
 replace (y-2) with (headroom q+g) by (unfold g;lia).
 rewrite zsplit. rewrite zsplit in Y.
 eapply evstep_trans;[exact R|exact Y].
Qed.
End lin3e208_bill.

Module lin3e208_token.
Import lin3r_rules lin3d31_child lin3e35_kap lin3e36_res lin3e136_gap lin3e197_turn lin3c9_glue lin3e93_sweep lin3e197_span lin3e204_digits
 lin3e204_marker lin3e204_room lin3e204_normal lin3e38_lvk lin3e204_end lin3e208_count lin3e208_bill.
Theorem return_bound ka i X n h b K c x Z j y :
 3<=ka -> S i<=i0K ka -> opening_result ka i X n h b K c x Z j ->
 far_enough ka y ->
 forall l r, exists u, (Z.of_nat u <= 60*p4 (S (P0K ka)))%Z /\ (p4 (S (S (PbK ka))) <= Z.of_nat u)%Z /\
 resume l (c7toks (keyE h) b++K) (3+n) x y r -[tm]->*
 dead ka i x y l u r.
Proof.
 intros A J O H l r.
 destruct (normalize _ _ _ _ _ _ _ _ _ _ _ A J O) as (W & G & k & M & _ & _ & R).
 destruct O as ((Stop & _ & C & Stack & _) & D & _).
 destruct (room ka i c x A J C D) as (Q & L & E & F).
 pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (p4_lin (P0K ka) ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as B. rewrite <-p4_eq in B.
 pose proof (p4_Lp (PbK ka)) as P.
 unfold far_enough in H.
 assert (U:(0<=gdead (S (PbK ka)) (endI ka i x y))%Z).
 { unfold gdead,endI,postI,backI. replace (S (PbK ka)-1) with (PbK ka) by lia.
   rewrite base_scale. lia. }
 unfold back in M.
 destruct (parent_bill _ _ _ _ y Q M ltac:(unfold PbK in *;lia)
   ltac:(unfold headroom;lia) U l (3*k+(3+n)) r) as (u & Exact & Bound & Y).
 exists u. split;[|split;[exact Bound|];eapply evstep_trans;[apply R|exact Y]].
 pose proof (budget _ _ _ _ _ A J Stop) as N.
 destruct (saved _ _ _ _ _ _ _ _ Stop E Stack) as (S0w & LS & _ & T0).
 rewrite T0 in R. unfold back in R.
 pose proof (normal_bill W x S0w n k G ltac:(unfold debit in L;lia) R) as Cost.
 unfold backI in *. unfold PbK in *.
 rewrite !base_scale in Exact. rewrite base_scale in F.
 pose proof (p4_Lp (P0K ka)). pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as LL. rewrite <-p4_eq in LL.
 lia.
Qed.
End lin3e208_token.

Module lin3e212_opening.
Import lin3r_rules lin3r_round lin3w_wipe lin3d31_child lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt lin3e196_born lin3c3_marker
 lin3c9_glue lin3e197_span lin3e204_room lin3e204_end lin3e205_pair lin3e208_token lin3e203_ret lin3e209_supply lin3e209_drop lin3e212_bill
 lin3e212_upper lin3e93_sweep.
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
Local Open Scope Z_scope. Local Open Scope nat_scope.
End lin3e212_opening.

Module lin3e356_parent.
Import lin3r_rules lin3d31_child lin3e35_kap lin3e36_res lin3e196_short lin3e197_turn lin3c9_glue lin3e197_span lin3e204_digits lin3e204_marker
 lin3e204_room lin3e204_normal lin3e38_lvk lin3e204_end lin3e208_count lin3e213_train lin3e136_gap lin3e208_bill lin3e354_saved lin3e356_saved
 lin3e93_sweep.
Theorem parent_sum ka i X n h b K c x Z j y :
 3<=ka -> S i<=i0K ka -> opening_result ka i X n h b K c x Z j ->
 far_enough ka y ->
 forall l r, exists u, (Z.of_nat u <= 60*p4 (S (P0K ka)))%Z /\ (p4 (S (S (PbK ka))) <= Z.of_nat u)%Z /\
 ((Z.of_nat u mod 4)=(Z.of_nat (atB ka i)+Z.of_nat x+3) mod 4)%Z /\
 resume l (c7toks (keyE h) b++K) (3+n) x y r -[tm]->*
 dead ka i x y l u r.
Proof.
 intros A J O H l r.
 destruct (normalize _ _ _ _ _ _ _ _ _ _ _ A J O) as (W & G & k & M & _ & _ & R).
 destruct O as ((Stop & _ & C & Stack & _) & D & _).
 destruct (room ka i c x A J C D) as (Q & L & E & F).
 pose proof (PZ ka A). pose proof (lZ ka A).
 pose proof (p4_lin (P0K ka) ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (p4_lin (S (PbK ka)) ltac:(unfold PbK;lia)) as B. rewrite <-p4_eq in B.
 pose proof (p4_Lp (PbK ka)) as P.
 unfold far_enough in H.
 assert (U:(0<=gdead (S (PbK ka)) (endI ka i x y))%Z).
 { unfold gdead,endI,postI,backI. replace (S (PbK ka)-1) with (PbK ka) by lia.
   rewrite base_scale. lia. }
 unfold back in M.
 destruct (parent_bill _ _ _ _ y Q M ltac:(unfold PbK in *;lia)
   ltac:(unfold headroom;lia) U l (3*k+(3+n)) r) as (u & Exact & Bound & Y).
 exists u. split;[|split;[exact Bound|];split;[|eapply evstep_trans;[apply R|exact Y]]].
 2: {
   destruct (saved_cells _ _ _ _ _ _ _ _ Stop E Stack) as (S0w & LS & _ & Cells & T0).
   rewrite T0 in R. unfold back in R.
   pose proof (normal_sum W x S0w n k G ltac:(unfold debit in L;lia) R) as Cost.
   pose proof (saved_width _ _ _ _ _ _ S0w Stop LS Cells) as Width.
   rewrite fourS in Exact. unfold debit in L. clear - L Exact Cost Width. lia.
 }
 pose proof (budget _ _ _ _ _ A J Stop) as N.
 destruct (saved _ _ _ _ _ _ _ _ Stop E Stack) as (S0w & LS & _ & T0).
 rewrite T0 in R. unfold back in R.
 pose proof (normal_bill W x S0w n k G ltac:(unfold debit in L;lia) R) as Cost.
 unfold backI in *. unfold PbK in *.
 rewrite !base_scale in Exact. rewrite base_scale in F.
 pose proof (p4_Lp (P0K ka)). pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as LL. rewrite <-p4_eq in LL.
 lia.
Qed.
End lin3e356_parent.
