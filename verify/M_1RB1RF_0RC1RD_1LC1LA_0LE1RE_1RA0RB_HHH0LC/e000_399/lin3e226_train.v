From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3d31_death lin3e17_any lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e98_train lin3e51_wake lin3d0_closure lin3e50_btrain lin3e121_law lin3e48_abse lin3e205_arrival lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition trainInput q p V := (4*p4 q-4-2*V-Z.of_nat (6*Lp p))%Z.
Definition trainResult q p V :=
 (16*absI (trainInput q p V) (dtsN p)+16)%Z.
Definition spanOK q p V :=
 10<=p /\ p+4<=q<=4*p /\ (0<V /\ 2*V<3*p4 q)%Z.
From L3 Require Import lin3e226_normal lin3e93_sweep.
Local Open Scope nat_scope.
Definition trainExit q p := q+p+2.
Theorem parent_train q p V W :
 spanOK q p V -> length W=S q -> (Ew W=4*V+4)%Z ->
 exists X k, length X=trainExit q p /\ Ew X=trainResult q p V /\
 forall l n r,
 cfgR l n (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l (3*k+n) (regP [0] X) (tc t1 *> r).
Proof.
 intros H L E.
 destruct (normal_parent _ _ _ _ H L E) as (Z & G & a & Lz & Ez & M & P).
 pose proof (proj2 (room_parent _ _ _ H)) as T. rewrite p4_eq in T.
 assert (Nw:Z<>[]) by (intro U;rewrite U in Lz;cbn in Lz;destruct H as (_ & D & _);lia).
 destruct (AnyE_dts2 p (Ew Z-Z.of_N G)%Z G 0%Z M ltac:(lia) ltac:(lia)) as (HA & HB & HC).
 destruct (abs_anyE [0] ltac:(repeat constructor) (dtsN p) _ _ Nw HA)
    as (Y & j & LY & EY & A). rewrite dtsN_length in LY.
 destruct (end_any Y _ ltac:(intro U;rewrite U in LY;cbn in LY;destruct H;lia) HC ltac:(lia))
    as (X & k & LX & EX & B).
 exists X,(k+j+a). split;[unfold trainExit;lia|]. split.
 - unfold trainResult. rewrite EX,EY,Ez. reflexivity.
 - intros l n r. eapply evstep_trans;[apply P|]. rewrite <-dts_dtsN.
   eapply evstep_trans;[exact (A l (3*a+n) (Db *> r))|].
   replace (3*(k+j+a)+n) with (3*k+(3*j+(3*a+n))) by lia. exact (B l _ r).
Qed.
