From L3 Require lin3e20_zone lin3e257_gate lin3e273_local lin3e277_rows lin3e287_level lin3e288_profile lin3e292_room lin3e294_result lin3e297_band lin3e38_lvk lin3e38_lvl lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_lvl lin3e257_gate lin3e273_local lin3e42_fast lin3e20_zone lin3e287_level lin3e297_band lin3e292_room lin3e288_profile lin3e277_rows lin3e38_lvk lin3e294_result.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma upper_scale ka v x u y a j w i :
 let d:=table_at ka v x u y a j w (S i) in let P:=dP d in
 P=PL ka (S (S i)) /\ dM d=((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z.
Proof.
 intros d P. destruct i as [|[|[|i]]];split;reflexivity.
Qed.
Lemma upper_regular ka v x u y a j w i :
 let d:=table_at ka v x u y a j w (S i) in let P:=dP d in
 3<=ka -> RegA P /\ (0<=4*dM d<=4^Z.of_nat P)%Z.
Proof.
 intros d P K. destruct (upper_scale ka v x u y a j w i) as [E F].
 fold d P in E,F. rewrite F,E. split;[apply regA_PL;assumption|].
 pose proof (standard_room ka (S i) K).
 pose proof (lin3e38_lvk.p4_lin (PL ka (S (S i))) ltac:(lia)). lia.
Qed.
Local Opaque outR lin3e230_cost.thirdGap.
Theorem finish_gap d r z p :
 let P:=dP d in let q:=S (Pnx P) in
 RegA P -> (4*dM d<=4^Z.of_nat P)%Z ->
 lin3e273_local.payable d r z -> lin3e277_rows.last_test d r z -> separation q p ->
 between_sizes P p (snd (lin3e294_result.finish d r z p)-2)%N.
Proof.
 destruct z as [[[j G] [g|]] [gf|]];try solve [intros P q R H M T;contradiction].
 intros P q R H [X [[L _] [V _]]] [_ [W B]] A.
 apply returned_band;[exact R| |exact L|exact W| |exact A].
 - change (4*outR d r j<=4^Z.of_nat P)%Z. lia.
 - rewrite Z2N.id by exact V. exact B.
Qed.
