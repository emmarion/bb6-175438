From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3d25_train lin3d28_dd lin3e17_any lin3e48_abse lin3e82_word lin3e86_obj lin3e88_pure lin3e51_wake lin3e90_inv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep lin3e98_train lin3e121_law lin3e201_wake lin3e12_place lin3e17_val.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_id p g r : 1<=p ->
 back1 p g r = trainR (map N.to_nat (dtsN p)) (Dd *> [S0]^^g *> r).
Proof.
 unfold back1. rewrite dts_dtsN. induction p;intro H;[lia|].
 destruct p;[reflexivity|]. rewrite dtr_S. cbn [dts trainR]. rewrite IHp by lia. reflexivity.
Qed.
Definition active q w V := length w=q /\ (Ew w=V)%Z.
Definition outval w G p := (64*absI (Ew w-Z.of_nat G) (dtsN p)+80)%Z.
Lemma raw_finish Y b : Y<>[] -> (b mod 4<=2)%N -> (1<=Ew Y-Z.of_N b)%Z ->
 exists W j, active (length Y+3) W (64*(Ew Y-Z.of_N b)+80)%Z /\
 forall l n rr, cfgR l n (regP [0] Y) (tc tE *> [S0]^^(N.to_nat b) *> Dd *> rr) -[tm]->*
 cfgK KV [0] W l (3*j+n) rr.
Proof.
 intros H M P.
 destruct (jumpE [0] ltac:(repeat constructor) tE (or_introl eq_refl) Y b H ltac:(lia))
  as (X & j & L & E & _ & J).
 set (d:=N.to_nat (b mod 4)).
 assert (D:(Ew X=Ew Y-Z.of_N b+Z.of_nat d)%Z) by (unfold d;lia).
 assert (A: d<3) by (unfold d;lia).
 assert (B: exists S, pureO ODd d=Some (S,true) /\ length S=3 /\
  (Eh [0%nat] (X++S)=64*(Ew Y-Z.of_N b)+80)%Z).
 { destruct d as [|[|[|d]]]; [| | |lia]; eexists; (split;[reflexivity|]);(split;[reflexivity|]);
   rewrite Eh_app3;unfold Eh;cbn [edg hv];lia. }
 destruct B as (S & O & LS & V).
 exists (X++S),j. split.
 - split;[rewrite length_app,L,LS;reflexivity|]. unfold Eh in V. cbn [hv] in V. lia.
 - intros l n rr. pose proof (J l n (Dd *> rr)) as R. fold d in R.
   unfold regU in R. exact (eq_rect _ (fun c => _ -[tm]->* c) R _ (pure_end [0] X d ODd S true l (3*j+n) rr O)).
Qed.
Definition ok_train w G p :=
 w<>[] /\ 1<=p /\ G mod 4<=2 /\
 (4^Z.of_nat p+12*Z.of_nat (length w+p+3)<=Ew w-Z.of_nat G)%Z.
Theorem across_train w G p : ok_train w G p ->
 exists W j, active (length w+p+3) W (outval w G p) /\
 (12*Z.of_nat (length w+p+3)<=outval w G p)%Z /\
 forall l n g r, cfgR l n (regP [0] w) (tc tE *> [S0]^^G *> back1 p g r) -[tm]->*
 cfgK KV [0] W l (3*j+n) ([S0]^^g *> r).
Proof.
 intros (H & P & M & V).
 destruct (AnyE_dts2 p (Ew w-Z.of_N (N.of_nat G)) (N.of_nat G) (12*Z.of_nat (length w+p+3))
  ltac:(change (N.of_nat G mod N.of_nat 4<=2)%N;rewrite <- Nat2N.inj_mod;lia) ltac:(lia) ltac:(lia)) as (A & B & C).
 destruct (abs_anyE [0] ltac:(repeat constructor) (dtsN p) _ _ H A) as (Y & a & L & E & R).
 rewrite dtsN_length in L.
 destruct (raw_finish Y _ ltac:(intro J;rewrite J in L;cbn [length] in L;lia) C ltac:(lia))
   as (W & b & [LW EW] & T).
 rewrite Nat2N.id in R. rewrite nat_N_Z in E,B.
 exists W,(b+a). split;[split;unfold outval;lia|]. split; [unfold outval;lia|].
 intros l n g r. rewrite train_id by lia.
 eapply evstep_trans;[apply R|].
 replace (3*(b+a)+n) with (3*b+(3*a+n)) by lia. apply T.
Qed.
