From L3 Require lin3e503_price lin3e508_bound lin3e508_dist lin3e510_credit lin3e510_spans lin3e93_sweep lin3r20_jumpc lin3s7_blk.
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
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e508_dist lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3e503_price lin3e508_bound lin3e510_credit lin3e510_spans lin3s7_blk lin3r20_jumpc lin3e93_sweep.
Local Open Scope Z_scope.
Lemma unit_credit y : residue15 y 9 64600 ->
 (y mod 16=8)%N /\ solvent y 0 0 8.
Proof.
 intros [z E]. change (p4 9) with 262144 in E.
 assert (D:(y mod 262144=91688)%N).
 { apply N2Z.inj. rewrite N2Z.inj_mod. change (Z.of_N 262144) with 262144.
   change (Z.of_N 91688) with 91688. pose proof (Z.mod_pos_bound (Z.of_N y) 262144 ltac:(lia)).
   rewrite Z.mod_eq in * by lia. lia. }
 split.
 - pose proof (N.div_mod y 262144 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (16384*(y/262144)+5730));lia.
 - apply credit_ok. rewrite lowW_mod. change (4^N.of_nat 9)%N with 262144%N.
   rewrite D. apply okb_ok;reflexivity.
Qed.
Lemma next_credit y t ka r a :
 (9<=t<=ka)%nat -> (t<=r)%nat -> 240*Z.of_nat r<=p4 t ->
 residue15 y t 64600 ->
 ~ (15|a) -> -p4 r<=a -> 2*a<=p4 r -> residue15 y ka a ->
 (y mod 16=8)%N /\ okW (lowW y (ka+r-1)).
Proof.
 intros K T B X A L U Y. destruct (unit_credit y (keep15 _ 9 t _ ltac:(lia) X)) as [R0 V].
 split;[exact R0|]. apply credit_ok. intros i I.
 destruct (le_dec i 8) as [D|D];[exact (V i D)|].
 destruct (le_dec (S i) (2*r)) as [J|J].
 { set (e:=Nat.min (S i) t).
   assert (E:(9<=e /\ e<=S i /\ e<=t)%nat) by (unfold e;lia).
   pose proof (quad_le 9 e ltac:(lia)) as R. change (p4 9) with 262144 in R.
   apply (large_step y i e 64600);try lia.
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
