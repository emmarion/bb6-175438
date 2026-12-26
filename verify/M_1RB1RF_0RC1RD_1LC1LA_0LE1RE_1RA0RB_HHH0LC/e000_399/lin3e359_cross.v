From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e17_val lin3c3_marker lin3e51_wake lin3e204_marker lin3e205_arrival lin3e205_pair lin3e51_sweepv lin3e208_value lin3e208_gaps lin3e197_bounds lin3e197_dash lin3e197_span lin3e204_end lin3e209_supply lin3e359_size lin3e359_low lin3e359_mark lin3e359_turn lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition inputV ka i x y u b :=
 (markV (P0K ka) (arriveV ka (S (S i))-Z.of_nat (gap4 ka (S (S i)) u b))
   - Z.of_nat (beyondDb ka i x y))%Z.
Definition first_cost p h :=
 tlenN (dtsN (S (S p)))+(14+h)+(6+6*Lp (wide p-1)).
Theorem regular_marker ka i c x y u b X n :
 3<=ka -> S (S (S i))<=i0K ka -> c<=4 ->
 drop_spec (P0K ka) (left_gap ka i c) x ->
 Z.of_nat y=top_exit (P0K ka) (left_gap ka i c) ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 b<=4 -> length X=2*P0K ka+3 -> Ew X=arriveV ka (S (S i)) ->
 let p:=P0K ka in let J:=inputV ka i x y u b in
 windowV p J /\
 forall l r, exists W G j, Rep (K1,[],tsize p,tailV p J) W G /\
 j+cl K1 [] W+N.to_nat G=n+cl K1 [0] X+gap4 ka (S (S i)) u b+first_cost p (beyondDb ka i x y) /\
 arrival4 ka (S (S i)) u b X n l
 (restE (S (PbK ka)) (endI ka i x y) ([S0]^^(6*Lp (wide p-1)) *> r)) -[tm]->*
 cfgK K1 [] W l j ([S0]^^(N.to_nat G) *> r).
Proof.
 intros H K C D Y U B L E p J.
 pose proof (regular_supply ka i c x y H ltac:(lia) C D Y) as S1. cbv zeta in S1.
 pose proof (gap_residue ka i c x y H ltac:(lia) C D Y) as M1.
 pose proof (before_train ka _ u b H K B U) as F.
 pose proof (high_value ka _ H K) as A.
 pose proof (Ew_ub X) as Q. rewrite L,E,<-p4_eq in Q.
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=p) by (unfold p;lia).
 unfold inputV in J. fold p in J,L,S1,A,F,Q.
 set (g:=gap4 ka (S (S i)) u b) in *.
 set (I:=(arriveV ka (S (S i))-Z.of_nat g)%Z) in *.
 set (h:=beyondDb ka i x y) in *.
 assert (Lo:(1000*p4 (S p)<=I)%Z) by (unfold I;lia).
 assert (Hi:(I+11<=p4 (S (2*p+3)))%Z) by (unfold I;lia).
 assert (Win:windowV p J).
 { pose proof (mark_interval _ _ P Lo Hi).
   split;[unfold bres,J,markV;lia|unfold J;lia]. }
 split;[exact Win|]. intros l r.
 pose proof (easy_train p I (N.of_nat h) P Lo Hi ltac:(unfold payDb in S1;lia)) as T.
 assert (M:Rep (K1,[0],2*p+3,I) X (N.of_nat g)).
 { split;[intro R;subst X;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|].
   unfold I,Eh. cbn [hv]. lia. }
 destruct (vobjXC_ok _ (OT (dtsN (S (S p))) (N.of_nat h)) _ T _ _ M l n
   (mk6 *> [S0]^^(6*Lp (wide p-1)) *> r)) as (W & G & j & R & Path & Cost).
 rewrite nat_N_Z in R,Path.
 change (Rep (KV,[0],tsize p,J) W G) in R.
 destruct (vmkC_ok _ _ _ _ _ (proj1 (regular_turn p J P Win)) R l j r)
  as (Z & a & k & O & Path2 & Cost2).
 exists Z,a,k. split;[exact O|]. split.
 - cbn [clS olen1] in Cost,Cost2. rewrite !Nat2N.id in Cost,Cost2. unfold first_cost. lia.
 - rewrite Nat2N.id in Path2. eapply evstep_trans;[|exact Path2].
   cbn [objsV] in Path. rewrite !Nat2N.id,dts_dtsN in Path.
   change (dts (S (S p))) with (6*Lp (PbK ka)::dts (PbK ka)) in Path.
   unfold arrival4,restE. replace (S (PbK ka)-1) with (PbK ka) by lia. exact Path.
Qed.
