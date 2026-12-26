From BusyCoq Require Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e221_start lin3e243_affine lin3e243_range lin3e244_five lin3e244_loop lin3e245_window lin3e249_five lin3e249_room lin3e249_size lin3e250_gaps lin3e275_back lin3e275_first lin3e275_resume lin3e38_up lin3e93_sweep lin3m2_ahalf.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e243_affine lin3e221_start lin3e243_range lin3e244_loop lin3e244_five lin3e249_room lin3m2_ahalf lin3e250_gaps lin3e38_up lin3e249_size lin3e249_five lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
From L3 Require Import lin3e275_first.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e35_kap.P0K lin3e35_kap.PK count5 lin3e241_size.odd4 lin3e245_fire.fourthSize lin3e246_stop.FourthState lin3e249_cross.sent5 lastV reset3 both3 Stack3.
From L3 Require Import lin3e275_back lin3e275_resume lin3e245_window.
Theorem bounded_256 :
 exists L R r y a dst,
 WOv (final5 (lastV+level5child)) *> 0inf=den R 0inf /\
 (p4 (lastV+level5child)<=Z.of_N (a-2) /\ Z.of_N a<=64*p4 (lastV+level5child))%Z /\
 Stack3 1 count5 128 241 58 14 L R r 32 5
   (reset3 5 (shift3 5 4 r) (rsOf (both3 5 r y)) a) dst /\
 c0 -[L3]->+ dst.
Proof.
 destruct level_five_overflow248 as (L & r & y & g & c & F & Y & G & T & P).
 pose proof (bounded_back 1 count5 112 209 50 12 L r y 3 g lastV c 32 3 ltac:(clear;lia) F front_lifts Y last_scale (proj2 G) T) as B.
 destruct (bounded_resume 1 count5 112 209 50 12 L r 32 y 3 lastV c 2
   ltac:(clear;change (7<=248);lia) eq_refl room256 window248 ltac:(clear;lia)
   F (proj1 Y) B) as (R & a & dst & E & V & Run & Next).
 exists L,R,r,y,a,dst. exact (conj E (conj V (conj Next (progress_trans _ _ _ _ P Run)))).
Qed.
