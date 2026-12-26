From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e123_tg lin3e51_sweepv lin3e51_vseg lin3e111_item lin3e123_chk lin3e197_span lin3e293_walk lin3e17_val lin3e0_fastphi lin3d25_train.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition terminal_train p :=
 [DBt (N.of_nat p) 1; DBt 3 (N.of_nat (p-3)); DBt 2 1; DBt 1 1; DBt 0 1].
Lemma terminal_split k : dtsN (3+k)=dsegN 3 k++dtsN 3.
Proof.
 induction k as [|k IH];[reflexivity|].
 rewrite Nat.add_succ_r. cbn [dtsN dsegN app]. rewrite IH. reflexivity.
Qed.
Lemma terminal_segments p : 3<=p ->
 segsOK (dtsN (S p)) (map toSeg (terminal_train p)).
Proof.
 intro H. unfold terminal_train. cbn [map toSeg]. rewrite !Nat2N.id.
 change (N.to_nat 0) with 0. change (N.to_nat 1) with 1.
 change (N.to_nat 2) with 2. change (N.to_nat 3) with 3.
 cbn [segsOK]. exists (dtsN p). split.
 - change (dtsN (S p)=(6*LpF (p+0))%N::dtsN p). rewrite Nat.add_0_r. reflexivity.
 - exists (dtsN 3). split.
   + pose proof (terminal_split (p-3)) as E. replace (3+(p-3)) with p in E by lia. exact E.
   + exists (dtsN 2). split;[reflexivity|]. exists (dtsN 1). split;[reflexivity|].
     exists ([]:list N). split;reflexivity.
Qed.
Lemma terminal_word p : 1<=p ->
 afterWord false (S p) = itemsV [XO (OA (dtsN (S p)) 0%N)] 0inf.
Proof.
 intro H. unfold afterWord,lin3e197_span.behind.
 replace (S p-1) with p by lia.
 rewrite dts_train by exact H.
 change (dtsN (S p)) with ((6*LpF p)%N::dtsN p).
 cbn [itemsV objsV map trainR]. rewrite LpF_eq,LpN_eq.
 replace (N.to_nat (6*N.of_nat (Lp p))) with (6*Lp p) by lia. reflexivity.
Qed.
