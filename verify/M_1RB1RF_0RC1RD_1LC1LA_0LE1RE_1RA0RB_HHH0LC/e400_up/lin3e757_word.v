From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e213_train lin3e216_room lin3e221_loop lin3e44_reach lin3e51_sweepv lin3e584_plan lin3e608_fold lin3e618_counter lin3e626_kind lin3e681_map lin3e684_advance lin3e714_train lin3e721_fund lin3e740_test lin3e740_train lin3e741_entry lin3e741_train lin3e756_wide lin3e757_bound lin3e757_wake lin3e93_frz lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e51_sweepv lin3e96_ind lin3e107_cfold lin3e608_fold lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e740_train lin3e93_frz lin3e626_kind lin3e741_train lin3e741_entry lin3e740_test lin3e684_advance lin3e721_fund lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque funded paidEnd afterSweep.
From L3 Require Import lin3e757_bound lin3e757_wake lin3e756_wide lin3e618_counter lin3e584_plan lin3e221_loop lin3e216_room lin3e213_train lin3e681_map lin3e93_sweep.
Local Open Scope nat_scope.
Theorem measured_B m j P q p b R c :
 let u:=bareEnd q p in
 3<=m -> trainRoom P q p -> paidEnd m u -> funded m true u ->
 c0 -[tm]->+ c -> suffix PlainB p=den R 0inf -> ceiling m j true u P ->
 measuredRear (altitude (level m) (S j)) m P q b R c ->
 exists dst T I,c -[tm]->+ dst /\ afterSweep m true u T I dst /\
 Wide m true u (outGap m true u T I) (outDigit true T I) j (if j =? 0 then Outer else Inner) dst.
Proof.
 intros u M Room Pay Size Start Tail Bound H.
 destruct (measure_wake _ m P q p b R c Room Tail H) as (mid & S0 & s & W & G & t & F & A & -> & Cap).
 destruct (wake_train _ _ _ _ Room F) as (a & E & B).
 destruct (vobjXC_ok s (lastTrain P p) a E W G A (Lpin m) t 0inf)
   as (W1 & G1 & t1 & Rep0 & Run & Eq).
 assert (V:fbehind (S p) 0 0inf=objsV [lastTrain P p] 0inf).
 { unfold fbehind,lastTrain. cbn [objsV map]. rewrite !lin3e44_reach.zeros_blank,dts_dtsN. reflexivity. }
 unfold counted in S0. rewrite V in S0.
 pose proof (evstep_trans _ _ _ _ S0 Run) as Path.
 pose proof (word_length P q p Room) as WL.
 destruct Room as (L & D & Q & U).
 assert (Y:u<=limit P) by (unfold u,bareEnd,limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 destruct a as [[[kind hd] y] I].
 assert (K:kind=K1 /\ hd=[] /\ y=u).
 { destruct B as [ (K & L0 & J & _) _]. destruct hd;[auto|discriminate]. }
 destruct K as (-> & -> & ->).
 destruct (frozen_step m u I W1 G1 t1 P _ M ltac:(lia) Y Pay Size B Rep0
   (progress_evstep_trans _ _ _ _ Start Path)) as (dst & Move & End).
 set (T:=span (K1,[],u,I) W1 G1 t1).
 exists dst,T,I. split;[exact (evstep_progress_trans _ _ _ _ Path Move)|]. split;[exact End|].
 refine (span_renew m j true u P T I dst Bound _ _ End).
 - set (e:=altitude (level m) (S j)) in *.
   pose proof (proj2 (proj2 (proj2 Bound))) as Scale. fold e in Scale.
   pose proof (compare_p4 (S (S (S P))) (e-5) ltac:(lia)) as X. rewrite !fourS in X.
   unfold T,span in *. rewrite Eq. rewrite fbL_len in Cap.
   cbn [lastTrain olen1]. rewrite Nat2N.id.
   replace (e-4) with (S (e-5)) by lia. rewrite fourS. lia.
 - exact (counter_bound s W G t _ _ K1 [] u I A (vobjXC_ok _ _ _ E)).
Qed.
