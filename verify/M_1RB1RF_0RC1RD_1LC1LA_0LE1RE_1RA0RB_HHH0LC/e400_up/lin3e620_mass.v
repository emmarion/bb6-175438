From L3 Require Import lin3e213_train lin3e216_room lin3e229_hit lin3e38_lvk lin3e42_fast lin3e20_zone lin3e237_value lin3e233_middle.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e239_cells lin3e276_enter lin3e233_word lin3e233_mark.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3e16_child.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e17_any lin3e107_cfold lin3e190_merge lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque price3 p4.
From L3 Require Import lin3e620_cash.
Local Open Scope Z_scope.
Lemma mass_upper P x g s m G :
 let q:=S (Pnx P) in
 RegA P -> 4*x<=4^Z.of_nat P -> 0<=hitValue P x (Z.of_N g) ->
 measured_child P x g s m -> Z.of_N G<=p4 q ->
 Z.of_nat (mass (FO q t1) s (N.to_nat m) (N.to_nat G))<=4096*p4 q.
Proof.
 intros q R X H T B. pose proof (exact_length _ _ _ _ _ G T) as U. fold q in U.
 pose proof (incoming_size _ _ _ R X H).
 pose proof (compare_p4 (P+P) q ltac:(unfold q,Pnx;lia)).
 pose proof (compare_p4 (pc3 P+2) q ltac:(unfold q,pc3,Pnx;lia)) as V.
 pose proof (lin3e38_lvk.p4_lin q ltac:(unfold q,Pnx;lia)) as A. rewrite <-p4_eq in A.
 rewrite p4_eq in V at 1. fold (FF (pc3 P)) in V.
 assert (W:(pc3 P+5<=q)%nat) by (unfold q,Pnx,pc3;lia).
 unfold yield3 in U. lia.
Qed.
Lemma odd_upper q p I W h :
 scales3 q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) W (N.of_nat h) ->
 Z.of_nat (cl K1 [0%nat] W+h)<=68*p4 q.
Proof.
 intros S0a [L U] R.
 pose proof (object_bound _ _ _ _ _ 0 S0a R) as A.
 unfold firstOdd in A. cbn [clS] in A.
 destruct R as (_ & Len & _ & V).
 unfold Eh in V. cbn [hv] in V. pose proof (Ew_ub W) as E.
 rewrite Len,<-p4_eq,fourS in E. pose proof (four_pos q). lia.
Qed.
