From L3 Require lin3e503_price lin3e508_bound lin3e508_dist lin3e510_credit lin3e510_size lin3e510_spans lin3e511_scale lin3e516_value lin3e93_sweep lin3r20_jumpc lin3s7_blk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e508_dist lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
From L3 Require Import lin3e510_size lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
From L3 Require Import lin3e510_size lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap.
From L3 Require Import lin3e93_sweep.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e223_place.upperP lin3e230_cost.thirdGap.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e237_amount.budget3.
From L3 Require Import lin3e516_value lin3e503_price lin3e508_bound lin3e510_credit lin3e510_spans lin3s7_blk lin3r20_jumpc lin3e93_sweep.
Local Open Scope Z_scope.
Definition reach_width d := widthR (spanT (S (S d))).
Lemma bump_bound d :
 1<=bump d /\ 65536*bump d<=p4 (reach_width d).
Proof.
 destruct (weight_bound d (d-1) ltac:(lia)) as [L U].
 assert (B:1<=boost /\ boost<=p4 128).
 { split;apply Z.lt_le_incl;reflexivity. }
 unfold bump. replace (reach_width d) with (128+widthR (spanT d))%nat by
   (unfold reach_width,widthR,spanT;lia).
 rewrite quad_plus. split;nia.
Qed.
Lemma first_credit y : residue15 y 7 6400 ->
 (y mod 1024=768)%N /\ solvent y 0 0 6.
Proof.
 intros [z E]. change (p4 7) with 16384 in E.
 assert (D:(y mod 16384=5888)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod. change (Z.of_N 16384) with 16384.
   change (Z.of_N 5888) with 5888. pose proof (Z.mod_pos_bound (Z.of_N y) 16384 ltac:(lia)).
   rewrite Z.mod_eq in * by lia. lia. }
 split.
 - pose proof (N.div_mod y 16384 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (16*(y/16384)+5));lia.
 - apply credit_ok. rewrite lowW_mod. change (4^N.of_nat 7)%N with 16384%N.
   rewrite D. apply okb_ok;reflexivity.
Qed.
Lemma third_credit y t ka r a :
 (7<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 residue15 y t 6400 ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 (y mod 1024=768)%N /\ okW (lowW y (ka+r-1)).
Proof.
 intros K T B X A L U Y. destruct (first_credit y (keep15 _ 7 t _ ltac:(lia) X)) as [R0 V].
 split;[exact R0|]. apply credit_ok. intros i I.
 destruct (le_dec i 6) as [D|D];[exact (V i D)|].
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(7<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 7 e ltac:(lia)) as R. change (p4 7) with 16384 in R.
   apply (large_step y i e 6400);try lia.
   - destruct (le_dec (S i) t).
     + unfold e. rewrite Nat.min_l by lia. pose proof (scale_bound (S i) ltac:(lia));lia.
     + unfold e. rewrite Nat.min_r by lia. lia.
   - exact (keep15 _ e t _ ltac:(lia) X).
   - intros [v Eq]. lia. }
 set (e:=Nat.min (S i) ka).
 assert (E:(r<=e /\ e<=S i /\ e<=ka /\ S i<=2*e)%nat) by (unfold e;lia).
 pose proof (quad_le r e ltac:(lia)).
 pose proof (scale_bound e ltac:(lia)).
 apply (large_step y i e a);try assumption;try lia.
 exact (keep15 _ e ka _ ltac:(lia) Y).
Qed.
