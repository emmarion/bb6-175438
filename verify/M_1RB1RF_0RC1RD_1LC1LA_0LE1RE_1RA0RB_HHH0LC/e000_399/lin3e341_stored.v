From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e38_sz.
Import ListNotations.
From L3 Require Import lin3e268_profile.
From Coq Require Import String.
From L3 Require Import lin3e288_class lin3e336_rows lin3e38_lvl lin3e336_class lin3e40_w4 lin3e9_inv lin3e11_inv.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma stored_marks d st :
 RegSz (dP d) -> residues d -> LvD d -> InvLd d st ->
 marks_ok (dP d) (gapsOf (dP d) (rsOf st)).
Proof.
 intros R (P & Lo & W) D ((Res & B & _) & _).
 pose proof (max_width d D) as M.
 unfold marks_ok,gapsOf. rewrite Forall_forall in Res,B |- *.
 intros g H. apply in_map_iff in H. destruct H as [y [<- Y]].
 apply row_mark;[exact R|exact P|exact (W y (Res y Y))|].
 specialize (B y Y). clear -B M Lo. lia.
Qed.
Definition high5 := higher 5 14 15 0 0.
Lemma high_res : residues high5.
Proof.
 split;[change (Z.of_nat (PL 5 3) mod 4=0);vm_compute;reflexivity|].
 split;[apply N2Z.is_nonneg|].
 change (forall y,y mod mZ 14=c4h 5 -> y mod 4=3).
 intros y E. rewrite <- (mod_mZ_4 14 y),E. exact (c4h_m4 5 ltac:(clear;lia)).
Qed.
Lemma trim_marks P xs j : marks_ok P (gapsOf P xs) ->
 marks_ok P (gapsOf P (skipn j xs)).
Proof.
 unfold marks_ok,gapsOf. rewrite <-skipn_map. intro H.
 match type of H with Forall _ ?ys => rewrite <- (firstn_skipn j ys) in H end.
 rewrite Forall_app in H. exact (proj2 H).
Qed.
