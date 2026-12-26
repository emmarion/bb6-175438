From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e624_price lin3e213_train lin3e214_end lin3e233_middle lin3e292_choose lin3e216_room lin3e292_end lin3e292_return lin3e292_sweep lin3e402_gate lin3e624_run lin3e624_vpaid lin3e628_space.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wide_v_credit o q p I :
 wide_separation q p -> lin3e233_middle.middle q I ->
 let w:=widthAt o p in let t:=creditAt o q p I in
 p4 w<=t /\ t+8*p4 w<=vLimit o*p4 (S q).
Proof.
 intros A M w t. destruct (wide_ranges _ _ _ A M) as (_ & B & C & D & E & _ & L & H).
 unfold t,w,vLimit,creditAt,widthAt. destruct o;rewrite !fourS;lia.
Qed.
Theorem wide_v_bill o q p I :
 wide_separation q p -> lin3e233_middle.middle q I ->
 let w:=widthAt o p in let t:=vBill o q p I in let y:=heightAt o q p in
 4*p4 w<=t /\ t+4*p4 w<=vLimit o*p4 y.
Proof.
 intros A M w t y.
 destruct (wide_v_credit o q p I A M) as (L & U).
 fold w in L,U. pose proof (trv_formula w (creditAt o q p I)) as T.
 unfold t,vBill. fold w.
 pose proof (four_pos w). pose proof (scale_square w ltac:(unfold w,widthAt;destruct A;destruct o;lia)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 w) ltac:(lia) L).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 w) ltac:(lia) U).
 unfold y,heightAt. fold w. rewrite p4plus.
 replace (vLimit o*(p4 w*p4 (S q))) with (p4 w*(vLimit o*p4 (S q))) by ring. nia.
Qed.
Lemma wide_size_cost o q p I B :
 wide_separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 let h:=p4 (heightAt o q p) in
 Z.of_nat (B+8*Lp (widthAt o p)+4*p+22)<=12*h /\
 p4 (p+q)<=h<=16*p4 (p+q).
Proof.
 intros A M L h. destruct (wide_ranges _ _ _ A M) as (_ & T & W & X & Y & _).
 pose proof (scale_square p ltac:(destruct A;lia)) as Z0.
 pose proof (compare_p4 q (heightAt o q p) ltac:(unfold heightAt,widthAt;destruct o;lia)).
 pose proof (compare_p4 (p+q) (heightAt o q p) ltac:(unfold heightAt,widthAt;destruct o;lia)).
 pose proof (compare_p4 (heightAt o q p) (S (S (p+q))) ltac:(unfold heightAt,widthAt;destruct o;lia)) as E.
 rewrite !fourS in E. unfold h. destruct o;cbn [widthAt] in *;nia.
Qed.
Lemma wide_B_cap o q p I B :
 wide_separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 backValue o q p I B<=8192*p4 (p+q).
Proof.
 intros A M L. destruct (wide_size_cost o q p I B A M L) as (H & _ & U).
 destruct (wide_v_bill o q p I A M) as (_ & T).
 pose proof (four_pos (widthAt o p)).
 pose proof (four_pos (heightAt o q p)).
 unfold backValue,score,totalLen,exitValue,sizeAt. unfold vBill,vLimit in T.
 unfold extent. destruct o;cbv iota.
 - lia.
 - change (2+heightAt false q p)%nat with (S (S (heightAt false q p))). rewrite !fourS. lia.
Qed.
Lemma wide_V_cap o q p I B :
 wide_separation q p -> lin3e233_middle.middle q I -> Z.of_nat B<=8*p4 q ->
 vAmount o (heightAt o q p) (vBill o q p I) (B+vSize o p-10)<=8192*p4 (p+q).
Proof.
 intros A M L. destruct (wide_size_cost o q p I B A M L) as (H & _ & U).
 destruct (wide_v_bill o q p I A M) as (T & _).
 pose proof (four_pos (widthAt o p)).
 pose proof (four_pos (heightAt o q p)).
 unfold vAmount,vSize,oneEnd,evenEnd. rewrite !fourS. destruct o;lia.
Qed.
