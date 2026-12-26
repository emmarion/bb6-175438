From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e224_rear lin3e227_relay lin3e230_loop lin3e259_block lin3e263_age lin3e263_scheme lin3e264_layout lin3e277_live lin3e279_rows lin3e279_suffix lin3r_rules.
From L3 Require Import lin3e221_loop.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_live lin3e259_block lin3e263_scheme lin3e264_layout lin3e279_suffix lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e224_rear lin3e230_loop lin3e279_rows.
Local Open Scope nat_scope.
Definition sent_turn n N l d f p A b Q top span gap v dst :=
 let ka:=level n in let ds:=layout d f p b Q in
 let ss:=buildAt ds (established A 1 b) Q (currentR ka A Q) top in
 let k:=pairsAt A Q in let i:=indexAt A Q in let t:=waitingAt A Q in
 exists u x, carryData ka (nextEight i) (twoExtra t) u x /\
 sent_rows ds ss (balanceAt ka i t) u x (relayLeft ka N k i t l) span gap v dst.
Local Opaque lin3e277_rows.stopped_rows sent_rows buildAt.
Theorem turn_send n N l Rt d f p A b Q top span gap v c :
 train_room (child_size (layout d f p b Q)) span gap v ->
 den Rt 0inf=train_suffix span gap v ->
 stopped_turn n N l Rt d f p A b Q top c ->
 exists dst, c -[tm]->* dst /\ sent_turn n N l d f p A b Q top span gap v dst.
Proof.
 intros H E (u & x & C & T).
 destruct (rows_send _ _ _ _ _ _ _ _ _ _ _ H E T) as (dst & Path & Sent).
 exists dst. split;[exact Path|]. exists u,x. exact (conj C Sent).
Qed.
Local Opaque lin3e264_step.compactInv stopped_turn stop_turn lin3e137_cnt.cntA train_room.
