From L3 Require lin3e313_five lin3e319_cut lin3e322_guard_run lin3e336_rows lin3e339_middle lin3e339_price_run lin3e339_witness lin3e38_lvl.
From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e319_cut lin3e313_five lin3e336_rows lin3e339_witness.
Local Open Scope nat_scope.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e257_gate.outR middle_cash lin3e41_tow.InvLd lin3e41_tow.Firstd lin3e339_middle.next_pay lin3e339_middle.next_marks.
From L3 Require Import lin3e339_middle.
Theorem middle_marks :
 marks_ok (PL 5 2) (next_marks row5 middle_cash 14) /\
 end_ok (PL 5 2) (next_pay row5 middle_cash 14).
Proof.
 destruct actual_middle as [D [st [A [F M]]]].
 exact (middle_scale 5 12 13 3 middle_cash st 14 ltac:(clear;lia) res_middle
   D A F ltac:(clear -M;rewrite M;lia)
   (proj2 (proj2 lin3e322_guard_run.middle_tests)) (proj1 lin3e339_price_run.middle_price) (proj2 lin3e339_price_run.middle_price)).
Qed.
