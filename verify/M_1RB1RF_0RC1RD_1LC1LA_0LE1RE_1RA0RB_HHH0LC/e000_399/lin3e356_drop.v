From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3w_wipe lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e17_val lin3c3_marker lin3e51_wake lin3e82_tok lin3e205_arrival lin3e204_end lin3e205_pair lin3e51_sweepv lin3e208_value lin3e208_gaps lin3e203_ret lin3e209_supply lin3e209_drop lin3e212_upper lin3e213_train lin3e356_down lin3e204_marker lin3e136_gap lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma gap_y ka i x y : 2<=y -> 0<beyondDb ka i x y ->
 (Z.of_nat (beyondDb ka i x y) mod 4=(Z.of_nat y-2) mod 4)%Z.
Proof.
 unfold beyondDb,endI,postI,gdead. intros L B.
 rewrite fourS in B |- *. lia.
Qed.
Theorem drop_sum ka i x y u c X n :
 3<=ka -> S (S (S i))<=i0K ka -> (0<atV ka i)%Z ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 c<=4 -> length X=2*P0K ka+3 -> Ew X=arriveV ka (S (S i)) ->
 (Z.of_nat n<=65*p4 (S (P0K ka)))%Z ->
 forall l r, exists v, (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z /\
 ((Z.of_nat v+Z.of_nat (afterV ka i x y u c)) mod 4=
   (Z.of_nat (n+cl K1 [0%nat] X+gap4 ka (S (S i)) u c)+Z.of_nat y+1) mod 4)%Z /\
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
 destruct (down_sum (tsize p) W (Ew W) (N.to_nat G+(h-b)) j ltac:(unfold tsize;lia)
   (conj Len eq_refl) ltac:(lia) ltac:(lia) ltac:(unfold b in Count; lia) l (mk6 *> r)) as (v & F & Sum & S1).
 exists v. split;[exact F|].
 unfold afterV. cbv zeta. fold p a g I h.
 assert (DB:(Z.of_nat h mod 4=(Z.of_nat y-2) mod 4)%Z) by
  (apply gap_y;clear - Y D Pos;lia).
 split.
 { unfold remains in Sum |- *.
   replace (markV p I - Z.of_nat h)%Z with (Ew W-Z.of_nat (N.to_nat G+(h-b)))%Z by lia.
   pose proof (mass_formula (S (S p))) as Train. unfold trainMass in Train.
   clear - Count Sum D DB Train Pos. lia. }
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
