From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e52_even lin3w_wipe.
From L3 Require Import lin3e213_train lin3e233_word lin3e233_middle lin3e77_real.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e292_room lin3e292_end lin3e136_fs lin3e292_choose lin3m2_ahalf lin3e292_sweep lin3e13_turn lin3e242_fall.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition backValue (o:bool) q p I B :=
 let e:=sizeAt o q p in
 (Z.of_nat (B+totalLen o q p)+score o q p I-4*Z.of_nat e+
   (if o then 1 else p4 (S e)-4))%Z.
Definition backState (o:bool) e (l:side) a :=
 if o then l {{C}}> [S1] *> [S0]^^a *> lin3e52_even.fzV e 0inf
 else exit4 e l a 0 0inf.
Lemma bare_tape o q p :
 frozenTape o q p 0inf=WOv (S (S p)) *> 0inf.
Proof.
 unfold frozenTape. rewrite zinf,WOv_fzB by lia. reflexivity.
Qed.
Local Opaque p4 score totalLen.
Theorem direct_return q p I W G l n :
 let o:=parity I in let e:=sizeAt o q p in
 separation q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) W G ->
 exists a, 2<=a /\ Z.of_nat a=backValue o q p I (n+clS (firstOdd q I) W+N.to_nat G) /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> WOv (S (S p)) *> 0inf) -[tm]->+
 backState o e l a.
Proof.
 intros o e A M R.
 assert (Q:2<=e) by (unfold e,sizeAt,extent,heightAt,widthAt;destruct o;destruct A;lia).
 destruct (sweep_direct q p I A M) as (S0a & H). fold o e in S0a,H.
 rewrite <-(bare_tape o q p).
 unfold backValue. fold e.
 destruct o.
 - destruct (freeze_V_blank _ _ _ e (score true q p I) Q S0a H W G R l [] n)
    as (a & Run & Eq).
   exists (S a). split;[lia|]. split;[lia|].
   unfold lin3w_wipe.CHr in Run. change (rs (repeat Tp a) _) with
     (rs (tl0 (repeat Tp (S a))) (lin3e52_even.fzV e 0inf)) in Run.
   rewrite rs_tl0_rep in Run. exact Run.
 - assert (U: (0<=p4 (S e))%Z) by (pose proof (four_pos (S e));lia).
   destruct (death_1_blank _ _ _ e (score false q p I) Q 0 S0a ltac:(lia) W G R l n)
     as (a & Run & Eq).
   exists a. split;[lia|]. split;[lia|].
   replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in Run by lia. exact Run.
Qed.
