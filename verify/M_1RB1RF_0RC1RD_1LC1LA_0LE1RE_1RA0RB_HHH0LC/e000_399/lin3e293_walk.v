From BusyCoq Require BB62 Helper.
From L3 Require lin3e52_even lin3w_wipe.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_asc lin3e9_inv lin3e9_ret lin3c9_glue lin3e292_return lin3e25_body lin3e61_bnd lin3e197_span lin3e242_fall.
Local Open Scope nat_scope.
Definition afterWord (o:bool) e :=
 if o then lin3e52_even.fzV e 0inf
 else mk6 *> lin3e197_span.behind e 0 0inf.
Lemma as_walk o e l Bs a : (2<=a)%N ->
 exists R R0 Us b, afterWord o e=den R 0inf /\
 ge2 Us /\ (2<=b)%N /\
 backState o e (ls l (btoks Bs)) (N.to_nat a)=Walk l (Us++Bs) b R0 /\
 gapsR Us ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
   [S0]^^(N.to_nat (a-2)) *> den R 0inf.
Proof.
 intro A. destruct o.
 - destruct (Fin_fzV61 e) as (R & E).
   exists R,R,(@nil N),a. split;[exact E|]. split;[constructor|].
   split;[exact A|]. split;[unfold backState,Walk;rewrite E;reflexivity|reflexivity].
 - assert (B:Fin (lin3e197_span.behind e 0 0inf)).
   { unfold lin3e197_span.behind. apply Fin_pow. apply Fin_trainR.
     apply Fin_app. apply Fin_pow. apply Fin_app. apply Fin_pow. exists (@nil run);reflexivity. }
   destruct (Fin_app mk6 _ B) as (R & F). destruct B as (R0 & E).
   exists R,R0,[a],2%N. split;[exact F|].
   split;[repeat constructor;exact A|]. split;[exact (N.le_refl _)|]. split.
   + unfold Walk,backState,exit4,lin3w_wipe.CHr. rewrite <-E,btoks_app,ls_app. reflexivity.
   + rewrite <-E,<-F. reflexivity.
Qed.
