From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e202_blank lin3e202_five lin3e218_space lin3e221_start lin3e227_relay lin3e229_test lin3e229_window lin3e230_fire lin3e234_scale lin3e235_resume lin3e236_deposit lin3e236_five lin3e236_push lin3e236_turns lin3e237_affine lin3e237_amount lin3e237_five lin3e237_next lin3e238_blank lin3e238_cross lin3e238_guard lin3e238_merge lin3e239_bound lin3e248_restart lin3e93_sweep.
From L3 Require Import lin3e248_restart.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e230_fire lin3e236_turns lin3e236_deposit lin3e236_push lin3e229_test.
Import ListNotations.
From L3 Require Import lin3e237_five lin3e237_next lin3e237_amount lin3e237_affine lin3e238_guard lin3e238_merge lin3e238_blank lin3e238_cross lin3e221_start lin3e202_blank lin3e229_window lin3e234_scale lin3e235_resume lin3e236_five lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e202_five lin3e218_space lin3e239_bound lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 lin3e228_loop.Loop lin3e228_free.Aligned balanceAt passesU third.
Local Opaque even3 keep3 depositSize lin3e236_back.issued triple lin3e236_back.stored3 after3 lin3e236_fresh.freshL.
Local Opaque ready4 lin3e228_two.twoTurns lin3e229_facts.fits lin3e229_facts.highLast lin3e227_first.placedL.
Local Opaque at4 allows3 budget3 synced balance3 even4.
Theorem interval120 z : even3 1<=z -> ample z (N.to_nat rear) ->
 exists L rs a g Rt b h dst,
 let rs':=after3 5 49 10 rs (N.to_nat a) in let y:=N.to_nat b in
 let r:=budget3 5 (last rs 0%Z) in
 List.length rs=2 /\ List.length rs'=4 /\
 ((8*p4 z<=Z.of_nat g)%Z /\ g<=N.to_nat rear) /\ keep3 1 g beyond=den Rt 0inf /\
 (p4 (third 5)<=2*Z.of_N (b-2))%Z /\ (p4 (depositSize 1)<=3*Z.of_nat h)%Z /\
 (2*Z.of_nat h<=p4 (even4 5))%Z /\
 ready4 5 49 10 rs (N.to_nat a) /\
 synced 5 (last rs' 0%Z) (Z.of_nat (y-2)) /\ allows3 5 r /\
 ready4 5 81 18 rs' y /\
 passesU 5 3 (balanceAt 5 105 24) (triple 5 81 18 rs' y) /\
 at4 5 count5 48 81 18 L Rt rs' y h r dst /\ c0 -[L3]->+ dst.
Proof.
 intros Zlo Zhi.
 destruct (interval64 z Zlo Zhi) as (L & rs & a & g & Rt & c & Len & Top & B & G & E & H & P).
 destruct (deposit_scale 1) as (D & A & _).
 destruct (push_third 1 count5 32 49 10 L Rt rs (N.to_nat a) c 2 3 (depositSize 1)
   A D (deposit_price _ _ B) four_lifts room96 window64 (le_n _) ltac:(rewrite Len;lia) H)
   as (X & b & h & d & U & V & R & O & Q & J).
 pose proof (space64 rs a b h Top R O) as Y.
 assert (Len2:List.length (after3 5 49 10 rs (N.to_nat a))=4)
   by exact (eq_trans X (f_equal S (f_equal S Len))).
 destruct (next_meet 1 count5 32 49 10 L Rt rs (N.to_nat a) b h d 2 3
   ltac:(intro W;rewrite W in Len;discriminate) R O U four_lifts room120 window96 (le_n _)
   X ltac:(change (S (S (List.length (after3 5 49 10 rs (N.to_nat a))))<=34);rewrite Len2;lia) J)
   as (_ & Sync & Eq & _ & Ready & Pass & e & T & Linked).
 pose proof (guard64 rs _ Len R) as F.
 destruct (linked_merge 5 count5 48 81 18 L Rt _ _ h _ e ltac:(clear;lia)
   (enough3 _ _ V) F Eq Linked) as (dst & Z0 & C).
 exists L,rs,a. exists g,Rt,b,h,dst. cbv zeta.
 split;[exact Len|]. split;[exact Len2|]. split;[exact G|]. split;[exact E|].
 split;[exact U|]. split;[exact V|]. split;[exact Y|]. split;[exact R|]. split;[exact Sync|].
 split;[exact F|]. split;[exact Ready|]. split;[exact Pass|]. split;[exact C|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ Q (progress_trans _ _ _ _ T Z0))).
Qed.
