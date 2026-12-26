From BusyCoq Require Helper TM.
From L3 Require Import lin3e233_mark lin3e233_end lin3e233_pass lin3e233_middle lin3e233_word lin3e197_span.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker lin3e107_cfold lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e426_down lin3e247_paid lin3e366_train lin3e246_phase lin3e426_train lin3e428_price lin3e403_word lin3e403_odd lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem bounded_train q h c l s m G :
 scales3 q (h-2) ->
 (s<=2*LpN q)%N ->
 (Z.of_nat (mass (FO q t1) s (N.to_nat m) (N.to_nat G))<=8*p4 q)%Z ->
 stoppedOdd q (mk6 *> lin3e197_span.behind h 0 0inf) c l s m G ->
 exists a, (2<=a)%N /\ (p4 (sizeD q (h-2))<=4*Z.of_N (a-2))%Z /\
 (Z.of_N a<=4*p4 (sizeD q (h-2)))%Z /\ c -[tm]->+ bare (sizeD q (h-2)) l a.
Proof.
 intros A L0 Bound (Hit & M & ->). set (p:=h-2) in *.
 set (I:=atOdd q s G) in *.
 destruct (odd_word_size q _ _ s G ltac:(destruct A;lia) Hit M) as (X & R & Width & C).
 assert (B:(p4 p<=Z.of_nat (paid4 p))%Z) by (rewrite paid4_eq;lia).
 rewrite C. replace h with (S (S p)) by (unfold p in *;destruct A;lia).
 rewrite (tail_blank p (paid4 p)).
 match goal with |- context [cfgS _ _ _ ?j _] =>
   destruct (vobjXC_ok _ _ _ (end3 q p I (paid4 p) A M B) X _ R l j 0inf)
     as (W & Z & u & Y & Run & T) end.
 rewrite Nat2N.id in Run,T.
 pose proof (stop_room (FO q t1) s (N.to_nat G) (N.to_nat m) (or_intror eq_refl) L0) as Room.
 cbn [clS firstOdd lin3e233_end.after3] in T. rewrite <-Width in T.
 match type of T with _ = ?j + _ =>
 replace j with (mass (FO q t1) s (N.to_nat m) (N.to_nat G)) in T by (clear - Room;lia) end.
 assert (Cost:(Z.of_nat (full KE [] W u (N.to_nat Z))<=8*p4 q+Z.of_nat (olen1 (lastObj p (paid4 p))))%Z).
 { unfold full. rewrite T,Nat2Z.inj_add. apply Z.add_le_mono_r. exact Bound. }
 destruct (bounded_after q p I W Z u l A M Y Cost) as (a & L & Price & Max & Path).
 exists a. exact (conj L (conj Price (conj Max (evstep_progress_trans _ _ _ _ Run Path)))).
Qed.
