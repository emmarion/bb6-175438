From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt lin3e17_any lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e196_born lin3c3_marker lin3e51_wake lin3e93_sweep lin3e205_turn lin3e205_collision lin3e204_marker lin3e205_fall lin3e205_four lin3e205_arrival.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition gap4 ka i u c := Z.to_nat (spent (P0K ka) (g3 ka i u c)).
Definition arrival4 ka i u c X n l r :=
 cfgR l n (regP [0] X) (tc t1 *> [S0]^^(gap4 ka i u c) *> mk6 *> r).
Theorem pair ka i u : 3<=ka -> S i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists c X n, birth_cost (P0K ka) c /\ c<=4 /\
 length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 forall l r, input ka i u l r -[tm]->+ arrival4 ka i u c X n l r.
Proof.
 intros H J U.
 destruct (collision ka i u H J U) as (Y & j & a & b & K & c & O & G & C).
 pose proof O as (_ & Cost & Small & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 destruct (fall _ _ P G) as (_ & _ & R).
 destruct (wake4 _ _ _ _ _ _ _ _ H J O) as (W & g & k & M & _ & _ & A).
 destruct (arrive _ _ _ _ H J M) as (X & t & L & V & T).
 exists c,X,(3*t+(3*k+(3+j))). split;[exact Cost|]. split;[exact Small|].
 split; [exact L|]. split;[exact V|].
 intros l r. eapply progress_evstep_trans;[apply C|]. eapply evstep_trans;[apply R|].
 eapply evstep_trans;[apply A|].
 specialize (T l (3*k+(3+j)) ([S0]^^(gap4 ka i u c) *> mk6 *> r)).
 unfold restE. replace (dts (P0K ka)) with (6*Lp (P0K ka-1)::dts (P0K ka-1)) in T.
 - exact T.
 - destruct (P0K ka);[lia|]. cbn [Nat.sub]. rewrite Nat.sub_0_r. reflexivity.
Qed.
Definition residual m (irr:bool) L :=
 let i:=if irr then 1 else 0 in
 resN L (List.map (lin3e78_old.chk (S m+2)) (seq (i+4) (cntA m irr-4))).
Lemma next m (irr:bool) L u r :
 let ka:=S m+2 in let i:=if irr then 1 else 0 in
 lin3w_wipe.CHr (resN L (List.map (lin3e78_old.chk ka) (seq (S (S i)) (cntA m irr-2)))) [2;u] [Tp] r =
 input ka (S (S i)) u (residual m irr L) r.
Proof.
 intros ka i. unfold residual,input. fold i ka.
 assert (M:4<=cntA m irr) by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m),irr;lia).
 replace (cntA m irr-2) with (S (S (cntA m irr-4))) by lia.
 replace (i+4) with (S (S (S (S i)))) by lia. reflexivity.
Qed.
