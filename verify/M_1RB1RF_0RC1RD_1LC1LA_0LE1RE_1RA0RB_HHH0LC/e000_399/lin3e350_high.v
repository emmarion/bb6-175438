From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e221_start lin3e229_window lin3e243_affine lin3e245_window lin3e249_room lin3e251_loaded lin3e251_loop lin3e251_size lin3e252_amount lin3e254_enter lin3e254_loop lin3e254_series lin3e350_via lin3e93_sweep lin3m2_ahalf.
From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e93_sweep lin3e249_room lin3e221_start lin3e243_affine lin3e229_window lin3m2_ahalf lin3e245_window lin3e251_loaded lin3e251_loop lin3e251_size lin3e252_amount lin3e254_series lin3e254_loop lin3e254_enter.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 lin3e241_size.odd4.
Local Opaque lin3e245_fire.fourthSize lin3e246_stop.FourthState lin3e246_phase.stoppedOdd lin3e247_contact.edge5 lin3e249_cross.sent5 lin3e249_size.lastV.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 lin3e241_size.odd4 lin3e245_fire.fourthSize lin3e246_stop.FourthState lin3e249_cross.sent5 lin3e249_size.lastV lin3e250_gaps.reset3 lin3e244_five.both3 lin3e244_loop.Stack3.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 lin3e241_size.odd4 lin3e245_fire.fourthSize lin3e249_size.lastV lin3e244_five.both3 lin3e244_loop.Stack3 lin3e249_size.level5child.
Local Opaque lin3e251_deposit.front4 fill3 shift3 rebuilt3 lin3e251_action.stored4.
Local Opaque lin3e253_merge.advance4 lin3e253_link.Linked4 budget4 lin3e253_space.waiting4 lin3e253_transfer.update4 lin3e253_start.seed4 lin3e252_class.allows4.
Local Opaque lin3e251_deposit.front4 fill3 shift3 rebuilt3 lin3e251_action.stored4 scale256.
Local Opaque lin3e253_merge.advance4 lin3e253_link.Linked4 budget4 lin3e253_space.waiting4 lin3e253_transfer.update4 lin3e253_start.seed4 lin3e252_class.allows4 Stack4 series4 lin3e254_affine.shift4.
From L3 Require Import lin3e350_via lin3e93_sweep.
Local Open Scope nat_scope.
Theorem via640 L src R r y A z :
 At256 L src R r y A z ->
 exists v g xs a dst,
 WOv (final5 scale256) *> 0inf=den R 0inf /\
 List.length xs=8 /\ (p4 scale256<=3*Z.of_nat g /\ Z.of_nat g<=96*p4 scale256)%Z /\
 Stack4 1 count5 320 625 154 38 L R r 32 17 xs a v 3 2 (full4 5 v g) dst /\
 src -[L3]->+ dst /\ (Z.of_nat g mod 4=Z.of_nat (N.to_nat A-2) mod 4)%Z.
Proof.
 intro Input. destruct (via512 L src R r y A z Input) as (rs & g & xs & a & c & E & Len & Seed & D & [Bound Cong] & H & P).
 set (v:=budget4 5 (last rs 0%Z)) in *.
 pose proof (seed_series 5 r 32 5 rs (N.to_nat A) 3 ltac:(clear;lia) Seed ltac:(clear - Len;lia)) as F.
 pose proof (frozen_start 1 count5 256 497 122 30 L R r 32 13 xs a v 3 g c
    ltac:(clear;lia) F H) as St.
 destruct (frozen_shape 5 v g) as (Empty & Free).
 destruct (stack4_step 1 count5 256 497 122 30 L R r 32 13 xs a v 3 1 (frozen4 5 v g) c 3 3 3
    ltac:(clear;change (7<=512);lia) eq_refl four_lifts front_lifts
    (Nat.le_trans 640 1024 count5 ltac:(clear;lia) room1024)
    window512 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear - D;lia) ltac:(clear;lia)
    ltac:(rewrite Empty;cbn [List.length];clear;lia) Free St)
    as (Len' & a' & dst & Run & Next).
 rewrite D in Len'.
 exists v. exists g. exists (rebuilt3 5 (shift3 5 16 r) (fill3 5 r 13 xs a)).
 exists a',dst. exact (conj E (conj Len' (conj Bound (conj Next (conj (progress_trans _ _ _ _ P Run) Cong))))).
Qed.
