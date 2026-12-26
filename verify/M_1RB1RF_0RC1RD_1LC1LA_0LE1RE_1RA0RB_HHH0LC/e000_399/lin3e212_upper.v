From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e35_kap lin3e36_res lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e17_val lin3c3_marker lin3e51_wake lin3e197_turn lin3e204_marker lin3e38_lvk lin3e82_tok lin3e48_abse lin3e205_arrival lin3e204_end lin3e205_pair lin3e51_sweepv lin3e208_value lin3e208_gaps lin3e203_ret lin3e203_train lin3e209_supply lin3e209_drop lin3e136_dv lin3e200_size lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_cost hs : N.of_nat (tlenN hs) = (6 * N.of_nat (length hs) + lin3e48_abse.sumN hs)%N.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [tlenN length lin3e48_abse.sumN]. lia. Qed.
Lemma train_budget p X n g : 10<=p -> length X=2*p+3 ->
 (Z.of_nat n<=65*p4 (S p))%Z -> (Z.of_nat g<=1000*p4 (S p))%Z ->
 (Z.of_nat (n+cl K1 [0%nat] X+g+(tlenN (dtsN (S (S p)))+(14+payDb p))) <= p4 (S (tsize p)))%Z.
Proof.
 intros A L B D.
 pose proof (train_cost (dtsN (S (S p)))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S (S p))) as C. rewrite <-p4_eq,base_scale in C.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as M. rewrite <-p4_eq in M.
 rewrite cl_P by (discriminate || reflexivity). cbn [hc tlen kT tc length].
 pose proof (lin3e35_cst.cellsW_le X).
 assert (F:(4096*p4 (S p)<=p4 (S (tsize p)))%Z).
 { replace (4096*p4 (S p))%Z with (p4 (S (S (S (S (S (S (S p)))))))) by (rewrite !base_scale;lia).
   rewrite !p4_eq. apply Z.pow_le_mono_r;unfold tsize;lia. }
 unfold payDb. lia.
Qed.
Theorem bounded_down q W V g n :
 2<=q -> active q W V -> (12*Z.of_nat q<=V)%Z -> (power q<=Z.of_nat g)%Z ->
 (Z.of_nat (n+cl KV [0%nat] W)<=p4 (S q))%Z ->
 forall l r, exists y, (p4 (S q)<=Z.of_nat y<=3*p4 (S q))%Z /\
 cfgK KV [0] W l n ([S0]^^g *> r) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train q (remains q V g) r).
Proof.
 intros H A B C T l r. destruct (covers _ _ _ _ H A C) as (M & D).
 destruct A as [L E]. pose proof (Ew_ub W) as U. rewrite L,E,<-p4_eq in U.
 assert (J:Rep (KV,[0],q,(V-Z.of_nat g)%Z) W (N.of_nat g)).
 { split;[intro F;rewrite F in L;cbn in L;lia|].
   split;[exact L|]. split; [reflexivity|]. unfold Eh;cbn [hv];lia. }
 destruct (death_V 0 q _ W _ H J ltac:(lia) ltac:(lia) D l n r) as (y & R & Y).
 rewrite Nat2N.id in R. exists y. split; [lia|exact R].
Qed.
Theorem bounded_drop ka i x y u c X n :
 3<=ka -> S (S (S i))<=i0K ka -> (0<atV ka i)%Z ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 c<=4 -> length X=2*P0K ka+3 -> Ew X=arriveV ka (S (S i)) ->
 (Z.of_nat n<=65*p4 (S (P0K ka)))%Z ->
 forall l r, exists v, (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z /\
 arrival4 ka (S (S i)) u c X n l (restE (S (PbK ka)) (endI ka i x y) r) -[tm]->*
 lin3w_wipe.CHr l [2;v] [Tp]
  (end_train (tsize (P0K ka)) (afterV ka i x y u c) (mk6 *> r)).
Proof.
 intros H J V Y U C L E N0 l r.
 pose proof (before_train ka _ u c H J C U) as B.
 pose proof (supply ka i x y H V Y) as D.
 pose proof (high_value ka _ H J) as A.
 pose proof (Ew_ub X) as Q. rewrite L,E,<-p4_eq in Q.
 pose proof (PZ ka H). pose proof (lZ ka H).
 set (a:=S (S i)) in *. set (p:=P0K ka) in *.
 set (g:=gap4 ka a u c) in *.
 set (I:=(arriveV ka a-Z.of_nat g)%Z).
 set (b:=payDb p) in *. set (h:=beyondDb ka i x y) in *.
 pose proof (easy_train p I (N.of_nat b) ltac:(lia)
   ltac:(unfold I;lia) ltac:(unfold I;lia) ltac:(unfold b,payDb;lia)) as T.
 assert (M: Rep (K1,[0],2*p+3,I) X (N.of_nat g)).
 { split; [intro R;subst X;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|].
   unfold I,Eh. cbn [hv]. lia. }
 destruct (vobjXC_ok _ (OT (dtsN (S (S p))) (N.of_nat b)) _ T _ _ M l n ([S0]^^(h-b) *> mk6 *> r)) as (W & G & j & P & R & Count).
 rewrite nat_N_Z in P,R.
 change (Rep (KV,[0],tsize p,(markV p I-Z.of_nat b)%Z) W G) in P.
 destruct P as (_ & Len & _ & Val). unfold Eh in Val. cbn [hv] in Val.
 pose proof (grown p I ltac:(lia) ltac:(unfold I;lia)) as Z. fold b in Z.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (tsize p+3)) ltac:(lia) ltac:(lia)) as Pos. fold (power (tsize p)) in Pos.
 pose proof (train_budget p X n g ltac:(lia) L N0 (proj2 B)) as Bound.
 cbn [clS olen1] in Count. rewrite !Nat2N.id in Count.
 destruct (bounded_down (tsize p) W (Ew W) (N.to_nat G+(h-b)) j ltac:(unfold tsize;lia)
   (conj Len eq_refl) ltac:(lia) ltac:(lia) ltac:(unfold b in Count; lia) l (mk6 *> r)) as (v & F & S1).
 exists v. split;[exact F|].
 unfold afterV. cbv zeta. fold p a g I h.
 unfold remains in S1 |- *.
 replace (markV p I - Z.of_nat h)%Z with (Ew W-Z.of_nat (N.to_nat G+(h-b)))%Z by lia.
 cbn [objsV] in R. rewrite !Nat2N.id,dts_dtsN in R.
 change (dts (S (S p))) with (6*Lp (PbK ka)::dts (PbK ka)) in R.
 unfold arrival4,restE. replace (S (PbK ka)-1) with (PbK ka) by lia.
 unfold h,beyondDb in R. fold (beyondDb ka i x y) in R |- *. fold h.
 rewrite zsplit in S1.
 eapply evstep_trans;[|exact S1].
 replace h with (b+(h-b)) at 1 by lia. rewrite zsplit. exact R.
Qed.
