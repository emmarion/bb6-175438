From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e202_blank lin3e202_five lin3e221_start lin3e229_window lin3e233_train lin3e241_size lin3e243_affine lin3e243_range lin3e244_five lin3e244_loop lin3e245_fire lin3e245_window lin3e246_stop lin3e247_train lin3e249_cross lin3e249_room lin3e249_size lin3e250_five lin3e250_gaps lin3e251_loaded lin3e251_loop lin3e251_size lin3e252_amount lin3e253_link lin3e253_merge lin3e253_space lin3e253_start lin3e253_transfer lin3e253_wait lin3e254_enter lin3e254_loop lin3e254_series lin3e275_back lin3e275_resume lin3e275_start lin3e328_opening lin3e329_third lin3e38_up lin3e93_sweep lin3m2_ahalf.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e233_train lin3e241_size lin3e245_fire.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e93_sweep lin3e246_stop lin3e247_train lin3e202_five lin3e249_room lin3e249_size lin3e249_cross lin3e221_start lin3e243_range lin3e202_blank lin3e243_affine lin3e229_window lin3e244_loop lin3e244_five lin3m2_ahalf lin3e250_gaps lin3e38_up lin3e275_back lin3e275_resume lin3e245_window lin3e251_loaded lin3e251_loop lin3e250_five lin3e251_size lin3e253_space lin3e253_merge lin3e252_amount lin3e253_transfer lin3e253_link lin3e253_start lin3e253_wait lin3e275_start lin3e254_series lin3e254_loop lin3e254_enter lin3e328_opening lin3e329_third.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 odd4.
Local Opaque fourthSize FourthState lin3e246_phase.stoppedOdd lin3e247_contact.edge5 sent5 lastV.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 odd4 fourthSize FourthState sent5 lastV reset3 both3 Stack3.
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 odd4 fourthSize lastV both3 Stack3 level5child.
Local Opaque lin3e251_deposit.front4 fill3 shift3 rebuilt3 lin3e251_action.stored4.
Local Opaque advance4 Linked4 budget4 waiting4 update4 seed4 lin3e252_class.allows4.
Local Opaque lin3e251_deposit.front4 fill3 shift3 rebuilt3 lin3e251_action.stored4 scale256.
Local Opaque advance4 Linked4 budget4 waiting4 update4 seed4 lin3e252_class.allows4 Stack4 series4 lin3e254_affine.shift4.
Section Bottom.
Variables (src:Q*tape) (L:side).
Hypothesis Inlet : open_at 1 (N.to_nat rear) lin3e202_blank.beyond src L.
Theorem with_level_five_overflow248 :
 exists r y g dst,
 series3 5 r 32 /\ (p4 (odd4 1)<=Z.of_nat y<=10*p4 (odd4 1))%Z /\
 (2*p4 (span4 1)<=Z.of_nat g<=p4 (z3 (fourthSize 5) (span4 1)))%Z /\
 FourthState 5 count5 112 209 50 12 L r y 3
   (sent5 (fourthSize 5) (span4 1) g lastV dst) /\
 src -[L3]->+ dst.
Proof.
 destruct (with_level_five_train248 src L Inlet) as (r & y & g & c & F & Y & G & T & P).
 unfold lin3e202_blank.beyond in T. rewrite lastV_eq in T.
 destruct (send5 1 count5 112 209 50 12 L r y 3 g lastV c last_scale (proj2 G) T)
   as (dst & Run & V).
 exists r,y,g,dst. exact (conj F (conj Y (conj G (conj V (progress_evstep_trans _ _ _ _ P Run))))).
Qed.
Theorem with_bounded_256 :
 exists R r y a dst,
 WOv (final5 (lastV+level5child)) *> 0inf=den R 0inf /\
 (p4 (lastV+level5child)<=Z.of_N (a-2) /\ Z.of_N a<=64*p4 (lastV+level5child))%Z /\
 Stack3 1 count5 128 241 58 14 L R r 32 5
   (reset3 5 (shift3 5 4 r) (rsOf (both3 5 r y)) a) dst /\
 src -[L3]->+ dst.
Proof.
 destruct with_level_five_overflow248 as (r & y & g & c & F & Y & G & T & P).
 pose proof (bounded_back 1 count5 112 209 50 12 L r y 3 g lastV c 32 3 ltac:(clear;lia) F front_lifts Y last_scale (proj2 G) T) as B.
 destruct (bounded_resume 1 count5 112 209 50 12 L r 32 y 3 lastV c 2
   ltac:(clear;change (7<=248);lia) eq_refl room256 window248 ltac:(clear;lia)
   F (proj1 Y) B) as (R & a & dst & E & V & Run & Next).
 exists R,r,y,a,dst. exact (conj E (conj V (conj Next (progress_trans _ _ _ _ P Run)))).
Qed.
Theorem with_bounded_512 :
 exists R r rs y b xs a dst,
 let v:=budget4 5 (last rs 0%Z) in
 WOv (final5 scale256) *> 0inf=den R 0inf /\
 List.length rs=2 /\ seed4 5 r 32 5 rs y /\
 List.length xs=6 /\ (p4 scale256<=3*Z.of_nat b /\ Z.of_nat b<=96*p4 scale256)%Z /\
 Linked4 1 count5 256 497 122 30 L R r 32 13 xs a (update4 5 v)
   (advance4 5 v (waiting4 5 b)) dst /\
 src -[L3]->+ dst.
Proof.
 destruct with_bounded_256 as (R & r & y & a & c & E & V & H & P).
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
 exists R,r,rs. exists (N.to_nat a). exists b.
 exists (rebuilt3 5 (shift3 5 12 r) (fill3 5 r 9 us a')). exists a2,dst.
 exact (conj E (conj Len (conj Seed (conj Len2
   (conj Bound (conj Next2 (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Run) Run2))))))).
Qed.
Theorem with_bounded_640 :
 exists R r v g xs a dst,
 WOv (final5 scale256) *> 0inf=den R 0inf /\
 List.length xs=8 /\ (p4 scale256<=3*Z.of_nat g /\ Z.of_nat g<=96*p4 scale256)%Z /\
 Stack4 1 count5 320 625 154 38 L R r 32 17 xs a v 3 2 (full4 5 v g) dst /\
 src -[L3]->+ dst.
Proof.
 destruct with_bounded_512 as (R & r & rs & y & g & xs & a & c & E & Len & Seed & D & Bound & H & P).
 set (v:=budget4 5 (last rs 0%Z)) in *.
 pose proof (seed_series 5 r 32 5 rs y 3 ltac:(clear;lia) Seed ltac:(clear - Len;lia)) as F.
 pose proof (frozen_start 1 count5 256 497 122 30 L R r 32 13 xs a v 3 g c
    ltac:(clear;lia) F H) as St.
 destruct (frozen_shape 5 v g) as (Empty & Free).
 destruct (stack4_step 1 count5 256 497 122 30 L R r 32 13 xs a v 3 1 (frozen4 5 v g) c 3 3 3
    ltac:(clear;change (7<=512);lia) eq_refl four_lifts front_lifts
    (Nat.le_trans 640 1024 count5 ltac:(clear;lia) room1024)
    window512 ltac:(lia) ltac:(clear;lia) ltac:(clear - D;lia) ltac:(lia)
    ltac:(rewrite Empty;cbn [List.length];lia) Free St)
    as (Len' & a' & dst & Run & Next).
 rewrite D in Len'.
 exists R,r,v. exists g. exists (rebuilt3 5 (shift3 5 16 r) (fill3 5 r 13 xs a)).
 exists a',dst. exact (conj E (conj Len' (conj Bound (conj Next (progress_trans _ _ _ _ P Run))))).
Qed.
End Bottom.
