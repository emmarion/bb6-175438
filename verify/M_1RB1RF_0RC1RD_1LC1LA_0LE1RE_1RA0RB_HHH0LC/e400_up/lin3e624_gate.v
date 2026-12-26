From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold lin3e213_train lin3e214_end lin3e116_abs lin3e233_middle.
Import ListNotations.
From L3 Require Import lin3e292_room lin3e292_train lin3e292_choose lin3e402_gate lin3e402_end lin3e402_finish lin3e126_dv lin3e624_price lin3e126_foldz lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem v_finish o q p I W G l n :
 let w:=widthAt o p in let y:=heightAt o q p in let t:=vBill o q p I in
 let s:=lane o y t in
 separation q p -> lin3e233_middle.middle q I -> Rep s W G ->
 exists dst, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ dst /\
 outcome o y t l (n+clS s W+N.to_nat G) dst.
Proof.
 intros w y t s A M R. unfold s in R |- *.
 destruct (v_bill o q p I A M) as (Low & High). fold w y t in Low,High.
 assert (P:20<=w /\ q<=2*w /\ w+5<=q) by (unfold w,widthAt;destruct A;destruct o;lia).
 pose proof (scale_square w ltac:(lia)) as SQ.
 assert (H:y=w+S q) by reflexivity.
 assert (M0:bres t=2).
 { unfold t,vBill. fold w. destruct w;[lia|apply bres_trv]. }
 set (g:=Z.to_N (2*p4 w)).
 assert (Z0:(Z.of_nat y<=4*Z.of_nat w+1)%Z) by lia.
 assert (Eq:Z.of_N g=(2*p4 w)%Z) by (unfold g;pose proof (four_pos w);lia).
 unfold lane,tag,headAt in R |- *. unfold vLimit in High.
 pose proof (four_pos y).
 destruct o.
 - destruct (one_gate y t g ltac:(lia) ltac:(unfold mdvZ;nia) M0 ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_one y t g W G l n Test Bound ltac:(lia) R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
 - destruct (even_gate y t g ltac:(lia) ltac:(unfold mdeZ;nia) M0 ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_even y t g W G l n Test Bound R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
Qed.
