From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e202_blank lin3e226_space lin3e227_start lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e202_blank lin3e226_space lin3e227_start lin3e93_sweep.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK lin3e218_return.depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e227_upper.UpInv zStart lin3e227_upper.zone lin3e20_zone.denZ lin3e221_loop.PairInv lin3e225_contact.highLeft exitSize.
Definition reserve n y b Rt :=
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z /\
 (16*p4 (exitSize n)<=Z.of_nat b)%Z /\
 tailAt n b beyond=den Rt 0inf.
