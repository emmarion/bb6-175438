(* lin3xs6_z_i44_wake: lin3i44_wake WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i44_wake. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e107_cfold lin3e111_marg lin3e44_reach lin3e471_margin lin3e471_wake lin3e608_fold lin3e626_kind lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e727_six lin3xs6_z_e727_six lin3e740_train lin3xs6_z_e740_train lin3e741_wake lin3e757_bound lin3e93_frz lin3e93_sweep lin3e96_ind lin3e98_frz0 lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e96_ind lin3e105_skel lin3e107_cfold lin3e111_marg lin3e608_fold lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e740_train lin3xs6_z_e740_train lin3e471_wake lin3e471_margin lin3e93_frz lin3e626_kind lin3e98_frz0 lin3e741_wake lin3e757_bound lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3i44_wake.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Definition measuredRearR (r:Z) e m P q b R c :=
 exists s W G a,funding r false P q b s /\ Rep s W G /\
 c=counted m s W G a (den R) /\ (Z.of_nat (span s W G a)<=p4 (e-5))%Z.
Definition paidAwakeR (r:Z) e m P q p c :=
 exists s W G t, margin r (p4 P) KE 0 (S q) 4 s /\ Rep s W G /\
 c=counted m s W G t (fbehind (S p) 0) /\
 (Z.of_nat (span s W G t + List.length (fbL (S p) 0)) <=
  p4 (e-5)+Z.of_nat (List.length (fzBL (S p) (Nfz (S p)))))%Z.
Theorem measure_wakeR r e m P q p b R c :
 (1<=r)%Z -> trainRoom P q p -> suffix PlainB p=den R 0inf -> measuredRearR r e m P q b R c ->
 exists dst,c -[tm]->* dst /\ paidAwakeR r e m P q p dst.
Proof.
 intros Rr Room Tail (s & W & G & t & F & A & -> & Cap).
 pose proof (wake_space _ _ _ Room) as [L0 U0].
 destruct Room as (L & D & Q & U).
 assert (Y:q+p+5<=limit P) by (unfold limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 pose proof (big_price P ltac:(lia)) as Big.
 destruct (bounds r (p4 P) KE 1 q b s Rr Big (small_cost P q ltac:(lia) ltac:(unfold limit in Y;lia)) F)
    as (x & M & B & C).
 destruct s as [[[k hd] j] I]. destruct F as [(-> & Len & -> & _) _].
 destruct hd as [|h [|i l]];cbn in Len;try discriminate.
 destruct (head_margin _ _ _ _ _ M B L0) as (H & Low & High & Cost & Next & Ratio).
 destruct (counted_head q (S p) I h 0 ltac:(lia) H Low High Cost W G A (Lpin m) t 0inf)
    as (W1 & G1 & t1 & Rep0 & Run & Eq).
 rewrite Nat.add_0_r,lin3e44_reach.zeros_blank in Run.
 unfold counted. rewrite <-Tail. eexists. split;[exact Run|].
 exists (woke q (S p) I),W1,G1,t1. split.
 2: { split;[exact Rep0|]. split;[reflexivity|].
      unfold span in *. rewrite Nat.add_0_r in Eq. rewrite Eq, Nat2Z.inj_add. exact (Z.add_le_mono _ _ _ _ Cap (Z.le_refl _)). }
 split.
 - unfold woke,fits. rewrite head_res. unfold new_res,bokP. destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
 - exists (frzM KE x (frzroom KE (S p))). split;[exact Next|].
   unfold keep,frzM in *. cbn [isV] in *. change (initialK false) with KE in C. lin3xs6_rel.resc.
Qed.
