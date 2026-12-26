From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e214_end lin3e216_room lin3e233_middle.
Import ListNotations.
From L3 Require Import lin3e292_room lin3e292_end lin3e292_choose lin3e402_gate lin3e292_sweep lin3e292_return lin3e624_price lin3e624_run lin3e624_vpaid lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma size_cost o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 let h:=p4 (heightAt o q p) in
 Z.of_nat (B+8*Lp (widthAt o p)+4*p+22)<=12*h /\
 p4 (p+q)<=h<=16*p4 (p+q).
Proof.
 intros A M L h. destruct (ranges _ _ _ A M) as (_ & T & W & X & Y & _).
 pose proof (scale_square p ltac:(destruct A;lia)) as Z0.
 pose proof (compare_p4 q (heightAt o q p) ltac:(unfold heightAt,widthAt;destruct o;lia)).
 pose proof (compare_p4 (p+q) (heightAt o q p) ltac:(unfold heightAt,widthAt;destruct o;lia)).
 pose proof (compare_p4 (heightAt o q p) (S (S (p+q))) ltac:(unfold heightAt,widthAt;destruct o;lia)) as E.
 rewrite !fourS in E. unfold h. destruct o;cbn [widthAt] in *;nia.
Qed.
Lemma B_cap o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 backValue o q p I B<=8192*p4 (p+q).
Proof.
 intros A M L. destruct (size_cost o q p I B A M L) as (H & _ & U).
 destruct (v_bill o q p I A M) as (_ & T).
 pose proof (four_pos (widthAt o p)).
 pose proof (four_pos (heightAt o q p)).
 unfold backValue,score,totalLen,exitValue,sizeAt. unfold vBill,vLimit in T.
 unfold extent. destruct o;cbv iota.
 - lia.
 - change (2+heightAt false q p)%nat with (S (S (heightAt false q p))). rewrite !fourS. lia.
Qed.
Lemma V_cap o q p I B :
 separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 vAmount o (heightAt o q p) (vBill o q p I) (B+vSize o p-10)<=8192*p4 (p+q).
Proof.
 intros A M L. destruct (size_cost o q p I B A M L) as (H & _ & U).
 destruct (v_bill o q p I A M) as (T & _).
 pose proof (four_pos (widthAt o p)).
 pose proof (four_pos (heightAt o q p)).
 unfold vAmount,vSize,oneEnd,evenEnd. rewrite !fourS. destruct o;lia.
Qed.
