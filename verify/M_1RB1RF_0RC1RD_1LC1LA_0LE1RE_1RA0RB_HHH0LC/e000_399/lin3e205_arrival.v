From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3d25_train lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e17_val lin3e98_train lin3e51_wake lin3e197_turn lin3e93_sweep lin3e204_room lin3e50_btrain lin3e205_fall lin3e205_four lin3e121_law lin3e48_abse lin3e49_te.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma end_any w G :
 w <> [] -> (G mod 4 <= 2)%N -> (1 <= Ew w - Z.of_N G)%Z ->
 exists X k, length X = length w+2 /\
   Ew X = (16 * (Ew w - Z.of_N G) + 16)%Z /\
   forall l n rr, cfgR l n (regU [0] w) ([S0]^^(N.to_nat G) *> Db *> rr) -[tm]->*
     cfgR l (3*k+n) (regP [0] X) (tc t1 *> rr).
Proof.
 intros A B C.
 destruct (lin3e98_train.jumpE [0] ltac:(repeat constructor) tE (or_introl eq_refl) w G A ltac:(lia))
   as (Y & j & L & E & _ & R).
 exists (Y ++ [pb (G mod 4);pD]),j. split; [rewrite length_app; cbn [length]; lia|].
 split; [rewrite Ew_pbD by lia; lia|].
 intros l n r. eapply evstep_trans; [exact (R l n (Db *> r))|].
 pose proof (ident_b [0] Y (G mod 4) l (3*j+n) r ltac:(lia)) as T.
 unfold rg in T. unfold regU. rewrite T. apply evstep_refl.
Qed.
Definition delta ka i := (2*p4 (S (P0K ka))-2-2*atV ka i)%Z.
Definition arriveV ka i := (16*absI (delta ka i) (dtsN (P0K ka))+16)%Z.
Lemma gap_even W G ka i : Rep (fourth ka i) W G -> (G mod 4<=2)%N.
Proof.
 intros (_ & _ & _ & H). unfold Eh in H. cbn [hv] in H.
 destruct (Ew4 W) as (b & M).
 pose proof (N.mod_lt G 4 ltac:(lia)) as B.
 pose proof (N.div_mod G 4 ltac:(lia)) as D.
 apply (f_equal Z.of_N) in D. rewrite N2Z.inj_add,N2Z.inj_mul in D.
 change (Z.of_N 4) with 4%Z in D. lia.
Qed.
Theorem arrive ka i W G : 3<=ka -> S i<=i0K ka -> Rep (fourth ka i) W G ->
 exists X k, length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
  forall l n r, cfgS (fourth ka i) W l n
    ([S0]^^(N.to_nat G) *> trainR (dts (P0K ka)) (Db *> r)) -[tm]->*
  cfgR l (3*k+n) (regP [0] X) (tc t1 *> r).
Proof.
 intros H J P. pose proof (gap_even _ _ _ _ P) as M.
 destruct P as (Nw & L & _ & E). unfold Eh in E. cbn [hv] in E.
 destruct (start4 ka i H J) as (Q & R & (_ & F) & _).
 assert (D:(Ew W-Z.of_N G=delta ka i)%Z) by (unfold delta;lia).
 pose proof (p4_Lp (P0K ka)) as T.
 unfold backI,left3,PbK in F. rewrite base_scale in F.
 destruct (AnyE_dts2 (P0K ka) (Ew W-Z.of_N G)%Z G 0%Z M ltac:(lia)
     ltac:(rewrite <-p4_eq;lia)) as (HA & HB & HC).
 destruct (abs_anyE [0] ltac:(repeat constructor) (dtsN (P0K ka)) _ _ Nw HA)
     as (Y & j & LY & EY & A). rewrite dtsN_length in LY.
 destruct (end_any Y _ ltac:(intro K;rewrite K in LY;cbn in LY;lia) HC ltac:(lia))
     as (X & k & LX & EX & B).
 exists X,(k+j). split;[unfold PbK in *;lia|].
 split;[unfold arriveV; rewrite EX,EY,D;reflexivity|].
 intros l n r. rewrite <- dts_dtsN.
 eapply evstep_trans;[exact (A l n (Db *> r))|].
 replace (3*(k+j)+n) with (3*k+(3*j+n)) by lia. apply B.
Qed.
