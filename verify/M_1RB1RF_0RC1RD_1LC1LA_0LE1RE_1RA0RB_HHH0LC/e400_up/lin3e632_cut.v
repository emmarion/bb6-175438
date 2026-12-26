From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r19_jump lin3e9_unit lin3e190_merge lin3e194_cut lin3e215_cut lin3e230_enter.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition spent P := Z.of_N (usedFN (FO P t1) (scN P) (scN P)).
Definition reading P x := (psiC P-x)%Z.
Definition weight P x := 2+cellsFN (FO P t1) (scN P)+Z.to_nat x.
Definition stopIndex P x := stopAt (FO P t1) (reading P x).
Definition stopGap P x := remGap (FO P t1) (reading P x).
Definition rowStop P x l r := boundary (FO P t1) (reading P x) (weight P x) l r.
Lemma exact_cost P x :
 lin3e194_cut.deficit (FO P t1) (reading P x)=(spent P-x)%Z.
Proof.
 unfold spent. rewrite used_psi by (try exact (or_intror eq_refl);unfold scN;cbn [maxSN];lia).
 rewrite N.sub_diag. unfold lin3e194_cut.deficit,reading,psiC. lia.
Qed.
Definition stopSpec P x :=
 let F:=FO P t1 in let i:=stopIndex P x in let h:=stopGap P x in
 Result F (reading P x) (weight P x) /\
 ((spent P<=x)%Z /\ i=0%N /\ Z.of_nat h=(x-spent P)%Z \/
  (x<spent P)%Z /\ (1<=i)%N /\ h<=3 /\ (N.of_nat h<usedFN F i 1)%N).
Theorem full_countdown P x l s n G r :
 1<=P -> (0<=x)%Z -> (s<=2*LpN (S P))%N ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=x)%Z ->
 let t:=ls l [2;6+3*N.to_nat s+N.to_nat n] in
 stopSpec P x /\ upAt P l s n G r -[tm]->* rowStop P x t r.
Proof.
 intros A X H E t.
 pose proof (flevel_bOf (S P) s G ltac:(lia) ltac:(lia)) as F.
 pose proof (proj2 (flevel_spec (S P) t1 s G _ l (N.to_nat n) r
   (or_intror eq_refl) ltac:(lia) H F)) as Run.
 replace (S P-1) with P in Run by lia.
 replace (N.to_nat (G-bOf (S P) s)) with (Z.to_nat x) in Run by lia.
 assert (M:(scN P<=maxSN (FO P t1))%N) by (unfold scN;cbn [maxSN];lia).
 destruct (to_boundary (FO P t1) (reading P x) (weight P x) (scN P) 2 (Z.to_nat x) t r
   (or_intror eq_refl) M ltac:(unfold offset,reading,psiC;rewrite Z2Nat.id by lia;reflexivity) eq_refl) as [D B].
 split.
 - split;[exact D|]. destruct D as (_ & _ & _ & J).
   unfold stopIndex,stopGap. rewrite exact_cost in J. intuition lia.
 - unfold scene in B. destruct (phiFN_O P (scN P)) as [U V]. rewrite U,V in B.
   replace (N.to_nat (scN P)) with (2*Lp P-2) in B by (unfold scN;rewrite LpN_eq;lia).
   exact (evstep_trans _ _ _ _ Run B).
Qed.
