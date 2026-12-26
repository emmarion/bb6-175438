From BusyCoq Require Helper.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e51_wakef lin3e213_train lin3e214_end lin3e233_middle.
Import ListNotations.
From L3 Require Import lin3e292_room lin3e292_choose lin3e402_gate lin3e402_end lin3e402_finish lin3e409_rows lin3e624_price lin3e621_exit lin3e197_span lin3e25_body lin3e59_chain lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition vTail (o:bool) y :=
 if o then mk6 *> lin3e197_span.behind (S y) 0 0inf
 else fzB (S y) 0inf.
Definition vAmount (o:bool) y t B :=
 (Z.of_nat (B+10)+(if o then oneEnd y t+p4 (S (S y))-4*Z.of_nat (S y)-6
 else evenEnd y t-4*Z.of_nat (S (S y))-5-Z.of_nat (tlen tE)))%Z.
Lemma v_large o q p I B :
 let y:=heightAt o q p in let t:=vBill o q p I in
 separation q p -> lin3e233_middle.middle q I ->
 (p4 y<=vAmount o y t B)%Z.
Proof.
 intros y t A M. destruct (v_bill o q p I A M) as (_ & T). fold t y in T.
 pose proof (four_pos (widthAt o p)).
 assert (Y:10<=y) by (unfold y,heightAt,widthAt;destruct A;destruct o;lia).
 pose proof (scale_square y Y).
 unfold vAmount,oneEnd,evenEnd. rewrite !fourS.
 change (tlen tE) with 0. unfold vLimit in T. destruct o;nia.
Qed.
Lemma v_form o y t B l dst :
 (1<=vAmount o y t B)%Z -> outcome o y t l B dst ->
 let v:=Z.to_nat (vAmount o y t B) in
 exitForm l v (vTail o y) dst.
Proof.
 intros L (X & U) v. unfold v,vAmount. destruct o; destruct U as [-> E].
 - left. eexists. split;[reflexivity|]. unfold died,lin3w_wipe.CHr,lin3e197_span.behind.
   unfold vAmount in L. cbv iota in L.
   match goal with |- context[Z.to_nat ?a + 2] => replace (Z.to_nat a+2) with X by lia end.
   replace (S y-1) with y by lia. replace (6*Lp y+2) with (S (S (6*Lp y))) by lia. reflexivity.
 - right. unfold frozen. unfold vAmount in L. cbv iota in L.
   match goal with |- context[S (Z.to_nat ?a)] => replace (S (Z.to_nat a)) with X by lia end.
   reflexivity.
Qed.
Lemma v_finite o y : Fin (vTail o y).
Proof.
 destruct o;[apply finite_after|apply lin3e59_chain.Fin_fzB;exists (@nil run);reflexivity].
Qed.
