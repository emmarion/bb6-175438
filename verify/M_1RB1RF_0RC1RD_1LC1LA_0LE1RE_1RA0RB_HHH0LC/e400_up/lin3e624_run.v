From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3d25_train.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold lin3e17_val lin3e51_wake lin3e233_word lin3e233_middle.
Import ListNotations.
From L3 Require Import lin3e292_room lin3e292_odd lin3e292_even lin3e292_train lin3e136_fs lin3e292_choose lin3e402_finish lin3e126_dv lin3e133_foldv lin3e133_vlife lin3e52_even lin3e624_price lin3e624_gate lin3e624_even lin3e624_odd lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition vSize o p := 8*Lp (widthAt o p)+4*p+18.
Lemma v_wake q p I W G l n :
 let o:=parity I in let w:=widthAt o p in let s:=lane o (S q) (creditAt o q p I) in
 separation q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) W G ->
 exists X U m, Rep s X U /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) 0inf) -[tm]->*
 cfgS s X l m ([S0]^^(N.to_nat U) *> trainR (dts w) (Dv *> 0inf)) /\
 m+clS s X+N.to_nat U+tlenN (dtsN w)+10=n+clS (firstOdd q I) W+N.to_nat G+vSize o p.
Proof.
 intros o w s A M R. unfold w,s,vSize,o,parity.
 destruct (Nat.even (bres I)) eqn:E.
 - destruct (even_contactV q p I 0 A M E W G R l n 0inf) as (X & U & m & P & Run & Eq).
   unfold fbehindV in Run. rewrite !zinf in Run. rewrite fbVL_len in Eq.
   exists X,U,m. split;[exact P|]. split;[exact Run|].
   change (m+clS (even_wake q p I) X+N.to_nat U+tlenN (dtsN p)+10=
     n+clS (firstOdd q I) W+N.to_nat G+(8*Lp p+4*p+18)). lia.
 - destruct (odd_contactV q p I 0 A M E W G R l n 0inf) as (X & U & m & P & Run & Eq).
   unfold fbehindV in Run. rewrite !zinf in Run. rewrite fbVL_len in Eq.
   exists X,U,m. split;[exact P|]. split;[exact Run|].
   change (m+clS (odd_wake q p I) X+N.to_nat U+tlenN (dtsN (S p))+10=
     n+clS (firstOdd q I) W+N.to_nat G+(8*Lp (S p)+4*p+18)). lia.
Qed.
Theorem v_sweep q p I W G l n :
 let o:=parity I in let s:=firstOdd q I in
 separation q p -> lin3e233_middle.middle q I -> Rep s W G ->
 exists dst,cfgS s W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) 0inf) -[tm]->+ dst /\
 outcome o (heightAt o q p) (vBill o q p I) l (n+clS s W+N.to_nat G+vSize o p-10) dst.
Proof.
 intros o s A M R.
 destruct (v_wake _ _ _ _ _ l n A M R) as (X & U & m & P & Run & Eq).
 destruct (train_ready o _ _ _ A M) as (H & L & B).
 pose proof (vtrainC_ok _ _ _ (train_after o _ _ _ H L B)) as T. rewrite dts_dtsN in T.
 destruct (T X U P l m (Dv *> 0inf)) as (Z & V & j & J & Move & Cost).
 destruct (v_finish o q p I Z V l j A M J) as (dst & Path & Out).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run Move) Path)|].
 unfold vBill,heightAt in Out. rewrite Cost in Out. fold o s in Eq.
 replace (n+clS s W+N.to_nat G+vSize o p-10) with
   (m+clS (lane o (S q) (creditAt o q p I)) X+N.to_nat U+tlenN (dtsN (widthAt o p))) by lia.
 exact Out.
Qed.
