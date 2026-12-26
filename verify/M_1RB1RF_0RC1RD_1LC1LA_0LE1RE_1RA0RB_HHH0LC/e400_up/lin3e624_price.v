From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e214_end lin3e116_abs lin3e233_middle.
Import ListNotations.
From L3 Require Import lin3e292_room lin3e292_choose lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition vLimit (o:bool) := if o then 2 else 3.
Definition vBill o q p I := trv (widthAt o p) (creditAt o q p I).
Lemma v_credit o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 let w:=widthAt o p in let t:=creditAt o q p I in
 p4 w<=t /\ t+8*p4 w<=vLimit o*p4 (S q).
Proof.
 intros A M w t. destruct (ranges _ _ _ A M) as (_ & B & C & D & E & _ & L & H).
 unfold t,w,vLimit,creditAt,widthAt. destruct o;rewrite !fourS;lia.
Qed.
Theorem v_bill o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 let w:=widthAt o p in let t:=vBill o q p I in let y:=heightAt o q p in
 4*p4 w<=t /\ t+4*p4 w<=vLimit o*p4 y.
Proof.
 intros A M w t y.
 destruct (v_credit o q p I A M) as (L & U).
 fold w in L,U. pose proof (trv_formula w (creditAt o q p I)) as T.
 unfold t,vBill. fold w.
 pose proof (four_pos w). pose proof (scale_square w ltac:(unfold w,widthAt;destruct A;destruct o;lia)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 w) ltac:(lia) L).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 w) ltac:(lia) U).
 unfold y,heightAt. fold w. rewrite p4plus.
 replace (vLimit o*(p4 w*p4 (S q))) with (p4 w*(vLimit o*p4 (S q))) by ring. nia.
Qed.
