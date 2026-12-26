From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e111_marg lin3e35_hcr lin3e44_reach lin3e471_margin lin3e471_wake lin3e608_fold lin3e626_kind lin3e707_cost lin3e714_reserve lin3e714_train lin3e727_six lin3e739_loose lin3e740_train lin3e93_frz lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_hcr lin3e96_ind lin3e105_skel lin3e111_marg lin3e608_fold lin3e707_cost lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e740_train lin3e739_loose lin3e471_wake lin3e471_margin lin3e93_frz lin3e626_kind lin3e93_sweep.
Local Open Scope nat_scope.
Lemma wake_space P q p :
 trainRoom P q p -> (BQ q<=frzroom KE (S p)<=16*p4 P)%Z.
Proof.
 intros (L & D & Q & U).
 unfold frzroom. cbn [isV]. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
 pose proof (pow4_L (S p)) as E. rewrite <-p4_eq,!p4S' in E.
 pose proof (small_cost p q L ltac:(unfold limit in U;lia)). pose proof (big_price p L).
 assert (M:(p4 (S (S p))<=p4 P)%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;lia).
 rewrite !p4S' in M. lia.
Qed.
Definition awake m P q p c :=
 exists s W G t, margin 16 (p4 P) KE 0 (S q) 4 s /\ Rep s W G /\
 c=counted m s W G t (fbehind (S p) 0).
Theorem wake_B m P q p b R c :
 trainRoom P q p -> suffix PlainB p=den R 0inf -> atRear m 16 P q b R c ->
 exists dst,c -[tm]->* dst /\ awake m P q p dst.
Proof.
 intros Room Tail (s & W & G & t & F & A & ->).
 pose proof (wake_space _ _ _ Room) as [L0 U0].
 destruct Room as (L & D & Q & U).
 assert (Y:q+p+5<=limit P) by (unfold limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 pose proof (big_price P ltac:(lia)) as Big.
 destruct (bounds 16 (p4 P) KE 1 q b s ltac:(lia) Big (small_cost P q ltac:(lia) ltac:(unfold limit in Y;lia)) F)
    as (x & M & B & C).
 destruct s as [[[k hd] j] I]. destruct F as [(-> & Len & -> & _) _].
 destruct hd as [|h [|i l]];cbn in Len;try discriminate.
 destruct (head_margin _ _ _ _ _ M B L0) as (H & Low & High & Cost & Next & Ratio).
 destruct (counted_head q (S p) I h 0 ltac:(lia) H Low High Cost W G A (Lpin m) t 0inf)
    as (W1 & G1 & t1 & Rep0 & Run & _).
 rewrite Nat.add_0_r,lin3e44_reach.zeros_blank in Run.
 unfold counted. rewrite <-Tail. eexists. split;[exact Run|].
 exists (woke q (S p) I),W1,G1,t1. split;[|exact (conj Rep0 eq_refl)].
 split.
 - unfold woke,fits. rewrite head_res. unfold new_res,bokP. destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
 - exists (frzM KE x (frzroom KE (S p))). split;[exact Next|].
   unfold keep,frzM in *. cbn [isV] in *. change (initialK false) with KE in C. lia.
Qed.
