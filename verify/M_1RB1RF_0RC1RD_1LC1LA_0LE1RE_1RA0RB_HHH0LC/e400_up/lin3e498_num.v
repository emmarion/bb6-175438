From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e9_unit lin3e9_inv lin3e35_hcr lin3e38_sz lin3e223_place.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_fin lin3e28_merge lin3e495_res lin3e498_short lin3e498_cross lin3e28_crit lin3e12_inv2 lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma high_exact ka : (6<=ka)%nat -> high_size ka=Z.of_nat (upperP ka).
Proof.
 intro K. pose proof (lK_Z ka ltac:(lia)).
 unfold high_size,upperP,Pnx,PK,P0K. rewrite p4_eq. lia.
Qed.
Lemma nat_test a b : (N.of_nat a<=?N.of_nat b)%N=Nat.leb a b.
Proof.
 destruct (Nat.leb a b) eqn:E.
 - apply Nat.leb_le in E. apply N.leb_le. lia.
 - apply Nat.leb_gt in E. apply N.leb_gt. lia.
Qed.
Lemma merge_numeric P k h d :
 merge_number (N.of_nat P) k h d=mwin false P k h d.
Proof.
 unfold merge_number,mwin,crB4.
 rewrite nat_test. replace (N.of_nat (2*P+1)) with (2*N.of_nat P+1)%N by lia.
 replace (N.of_nat (S P)) with (N.of_nat P+1)%N by lia. reflexivity.
Qed.
Lemma high_mod P h c : RegSz P -> (S h<=P)%nat ->
 (AP P+4-(c-c mod 4)) mod mZ h=
 (-12-3*Z.of_N (N.of_nat P)+4-(c-c mod 4)) mod mZ h.
Proof.
 intros R H. rewrite (AP_R _ R). pose proof (L_A _ R).
 set (x:=-12-3*Z.of_N (N.of_nat P)+4-(c-c mod 4)).
 replace (6*Z.of_N (LpN P)-3*Z.of_nat P-10+4-(c-c mod 4))
   with (x+8*4^Z.of_nat P) by (unfold x;lia).
 replace (Z.of_nat P) with (Z.of_nat (P-S h)+Z.of_nat (S h)) by lia.
 rewrite Z.pow_add_r by lia. rewrite Z.mul_assoc. unfold mZ. apply Z.mod_add. apply Z.pow_nonzero;lia.
Qed.
Lemma land_numeric P h c : RegSz P -> (S h<=P)%nat ->
 land_number (N.of_nat P) h c=Wok2 P h c.
Proof.
 intros R H. unfold land_number,Wok2.
 rewrite nat_test,(high_mod _ _ _ R H),Nat2N.inj_sub. reflexivity.
Qed.
Theorem high_numeric ka i t h :
 (6<=ka)%nat -> (S h<=upperP ka)%nat ->
 (high_test ka i t h=(true,true) <->
 highWindow ka h (ka+5) (upper_res ka i t (S h))).
Proof.
 intros K H. unfold high_test,highWindow,D02K. fold (upperP ka).
 rewrite high_exact by exact K.
 replace (Z.to_N (Z.of_nat (upperP ka))) with (N.of_nat (upperP ka)) by lia.
 rewrite land_numeric by (try exact H;apply regP2;lia).
 rewrite merge_numeric,p4_eq. split;[intro E;inversion E;auto|intros [A B];rewrite A,B;reflexivity].
Qed.
