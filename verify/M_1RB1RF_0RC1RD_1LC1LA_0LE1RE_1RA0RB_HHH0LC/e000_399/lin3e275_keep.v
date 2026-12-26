From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e221_start lin3e229_window lin3e243_affine lin3e244_five lin3e245_window lin3e249_room lin3e251_loaded lin3e251_loop lin3e251_size lin3e252_amount lin3e253_link lin3e253_merge lin3e253_space lin3e253_start lin3e253_transfer lin3e253_wait lin3e275_first_run lin3e275_start lin3e93_sweep lin3m2_ahalf.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e243_affine lin3e229_window lin3e221_start lin3e244_five lin3e245_window lin3e251_loaded lin3e251_loop lin3e249_room lin3m2_ahalf lin3e251_size lin3e253_space lin3e253_merge lin3e252_amount lin3e253_transfer lin3e253_link lin3e253_start lin3e253_wait lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 lin3e241_size.odd4 lin3e245_fire.fourthSize lin3e249_size.lastV both3 lin3e244_loop.Stack3 lin3e249_size.level5child.
Local Opaque lin3e251_deposit.front4 fill3 shift3 rebuilt3 lin3e251_action.stored4.
Local Opaque advance4 Linked4 budget4 waiting4 update4 seed4 lin3e252_class.allows4.
From L3 Require Import lin3e275_start.
Theorem bounded_512 :
 exists L R r rs y b xs a dst,
 let v:=budget4 5 (last rs 0%Z) in
 WOv (final5 scale256) *> 0inf=den R 0inf /\
 List.length rs=2 /\ seed4 5 r 32 5 rs y /\
 List.length xs=6 /\ (p4 scale256<=3*Z.of_nat b /\ Z.of_nat b<=96*p4 scale256)%Z /\
 Linked4 1 count5 256 497 122 30 L R r 32 13 xs a (update4 5 v)
   (advance4 5 v (waiting4 5 b)) dst /\
 c0 -[L3]->+ dst.
Proof.
 destruct lin3e275_first_run.bounded_256 as (L & R & r & y & a & c & E & V & H & P).
 rewrite reset_fresh3 in H.
 set (rs:=rebuilt3 5 (shift3 5 4 r) (both3 5 r y)) in *.
 assert (Len:List.length rs=2) by (unfold rs;rewrite rebuilt3_len;apply both_length).
 destruct (start256 _ (proj1 V)) as (A & B).
 assert (Upper:(Z.of_nat (N.to_nat a)<=64*p4 scale256)%Z).
 { clear - V. pose proof (proj2 V) as T.
   change (Z.of_N a<=64*p4 scale256)%Z in T. lia. }
 destruct (start_bounded 1 count5 128 241 58 14 L R r 32 5 rs (N.to_nat a) c 2 3 3 scale256
    ltac:(clear;change (7<=256);lia) eq_refl four_lifts front_lifts
    (Nat.le_trans 384 1024 count5 ltac:(clear;lia) room1024)
    window256 ltac:(lia) ltac:(clear;lia) ltac:(clear - Len;lia) ltac:(clear - Len;lia)
    ltac:(rewrite Len;clear;change (30<=96)%Z;lia)
    double256 (conj A Upper) ltac:(intro U;rewrite U in Len;discriminate) B H)
    as (Seed & Guard & Len' & a' & b & mid & Bound & Run & Next).
 rewrite Len in Len'.
 set (us:=rebuilt3 5 (shift3 5 8 r) (fill3 5 r 5 rs (N.to_nat a))) in *.
 change (List.length us=4) in Len'.
 set (v:=budget4 5 (last rs 0%Z)) in *.
 destruct (wait_step 5 b v ltac:(clear;lia) Guard (proj1 (proj2 (proj2 (proj2 Next)))))
   as (Act & Pre).
 destruct (linked_step4 1 count5 192 369 90 22 L R r 32 9 us a' v (waiting4 5 b)
    mid 2 3 3 _ ltac:(clear;change (7<=384);lia) eq_refl four_lifts front_lifts
    (Nat.le_trans 512 1024 count5 ltac:(clear;lia) room1024)
    window384 ltac:(lia) ltac:(clear;lia) ltac:(clear - Len';lia) Act Pre Next)
    as (Len2 & a2 & dst & Run2 & Next2).
 rewrite Len' in Len2.
 exists L,R,r,rs. exists (N.to_nat a). exists b.
 exists (rebuilt3 5 (shift3 5 12 r) (fill3 5 r 9 us a')). exists a2,dst.
 exact (conj E (conj Len (conj Seed (conj Len2
   (conj Bound (conj Next2 (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Run) Run2))))))).
Qed.
