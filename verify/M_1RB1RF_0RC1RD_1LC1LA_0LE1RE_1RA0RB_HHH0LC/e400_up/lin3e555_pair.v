From L3 Require lin3e27_geo lin3e35_kap lin3e39_inst lin3e39_link lin3e493_match lin3e511_scale lin3e514_deficit lin3e522_origin lin3e522_turn lin3e554_origin lin3e555_age lin3e93_sweep lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e9_inv lin3e35_kap lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e514_deficit lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e511_scale lin3e522_origin lin3e554_origin lin3e522_turn lin3e493_match lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Lemma tick_algebra s f a l k x m u v :
 15*(s-x)=f+a+u*m -> 15*vL l k x= -(l-1)*a+v*m ->
 15*(s-scG l k x)=f+l*a+(u-v)*m /\
 15*vL l k (scG l k x)= -(l-1)*(l*a)+l*v*m.
Proof.
 intros E V. split.
 - replace (15*(s-scG l k x)) with (15*(s-x)-15*vL l k x) by (unfold scG,vL;ring).
   rewrite E,V. ring.
 - rewrite vL_scG. replace (15*(l*vL l k x)) with (l*(15*vL l k x)) by ring.
   rewrite V. ring.
Qed.
Lemma start_pair ka t h :
 (60<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let a:=variation ka (2+2*t) in
 exists u v, 15*(skew ka-ageBase ka t)=floorPart ka+a+u*mZ h /\
 15*vL lam3 (kap3K ka) (ageBase ka t)= -(lam3-1)*a+v*mZ h.
Proof.
 intros K W. induction t as [|t IH].
 - destruct (first_variation ka 2 h K ltac:(lia) ltac:(unfold spanT;lia) W) as [u E].
   destruct (velocity ka 2 h K ltac:(lia) ltac:(unfold spanT;lia) W) as [v V].
   exists u,v. cbv zeta. unfold ageBase. rewrite first_upper by exact K. exact (conj E V).
 - destruct IH as (u & v & E & V). exists (u-v),(lam3*v).
   cbv zeta. rewrite variation_shift. exact (tick_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Lemma history_pair ka t j h :
 (60<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 let a:=muL lam3^Z.of_nat j*variation ka (2+2*t) in
 exists u v, 15*(skew ka-ageValue ka t j)=floorPart ka+a+u*mZ h /\
 15*vL lam3 (kap3K ka) (ageValue ka t j)= -(lam3-1)*a+v*mZ h.
Proof.
 intros K W. induction j as [|j IH].
 - cbv zeta. change (muL lam3^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
   exact (start_pair ka t h K W).
 - destruct IH as (u & v & E & V).
   exists (u-4*v),(muL lam3*v). cbv zeta.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc.
   exact (age_algebra _ _ _ _ _ _ _ _ _ E V).
Qed.
Theorem history_residue ka t j h x :
 (60<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 15*Z.of_N x=ageSmall (2+2*t) j+p4 ka*ageHigh (2+2*t) j ->
 ageValue ka t j mod mZ h = (-3*Z.of_nat (upstairs ka)-9-Z.of_N x) mod mZ h.
Proof.
 intros K W X. destruct (history_pair ka t j h K W) as (u & v & E & _).
 apply (cancel15 _ _ _ u). fold (skew ka).
 replace (15*(skew ka-Z.of_N x-ageValue ka t j)) with
    (15*(skew ka-ageValue ka t j)-15*Z.of_N x) by ring.
 rewrite E,X. unfold ageSmall,ageHigh,stretched,floorPart,variation. ring.
Qed.
