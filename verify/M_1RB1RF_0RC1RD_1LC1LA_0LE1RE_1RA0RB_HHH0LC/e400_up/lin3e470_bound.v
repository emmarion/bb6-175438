From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e331_unit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e123_tg lin3e336_piece lin3e338_segment lin3e111_item lin3e336_object lin3e123_data lin3e123_chk lin3e344_train lin3e429_limit lin3e299_loose lin3e38_sz lin3e213_train lin3e297_threshold lin3e227_upper lin3e105_skel lin3e93_sweep.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition loose_gap Q u := Z.to_N (u-tollL Q).
Lemma loose_band Q u :
 RegSz Q -> loose_offer Q u ->
 2^(2*Z.of_nat Q)<=Z.of_N (loose_gap Q u)<=2^(4*Z.of_nat Q+8).
Proof.
 intros R [_ [Low High]].
 pose proof (proj2 (costs_positive _ R)) as T.
 pose proof (lin3e38_sz.L_A _ R) as L.
 pose proof (lin3e38_sz.A_big _ R) as B.
 rewrite fourS in Low. rewrite p4_eq in Low.
 assert (H:4^Z.of_nat Q<=u-tollL Q).
 { unfold tollL. rewrite UK_R by exact R. lia. }
 unfold loose_gap. rewrite Z2N.id by lia. rewrite <-p4_powz,p4_eq.
 replace (4*Z.of_nat Q+8) with (2*Z.of_nat (Q+Q)+8) by lia.
 rewrite Z.pow_add_r by lia. rewrite <-p4_powz. change (2^8) with 256.
 pose proof (four_pos (Q+Q)). lia.
Qed.
Definition at_loose Q r :=
 A (long_train Q) (Z.of_nat r) (2*Z.of_nat Q) (4*Z.of_nat Q+8).
Lemma loose_section Q u R :
 RegSz Q -> loose_offer Q u ->
 let g:=loose_gap Q u in
 SectionR [at_loose Q (rN g)] (runsZ Q [loose Q u] R) R.
Proof.
 intros D U g. pose proof (proj1 D) as L.
 assert (H:(1<=Q)%nat) by lia.
 exists [pack_row Q [] g]. split.
 - change (den (placed_run Q g R) 0inf=itemsV [pack_row Q [] g] (den R 0inf)).
   unfold placed_run. rewrite trailRuns_den. exact (packed_unit _ _ _ _ H).
 - constructor;[|constructor].
   unfold pack_row,packA,at_loose,A. cbn [toS toIt toOb inItB inOB].
   rewrite combined,explicit_gaps. split;[exact (long_segments _ H)|].
   rewrite Nat2Z.id. exact (conj eq_refl (loose_band _ _ D U)).
Qed.
