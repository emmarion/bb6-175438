(* lin3xs6_z_xg0_rest: lin3xg0_rest WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xg0_rest. *)
From L3 Require lin3b1_jump lin3e123_tg lin3e134_tok lin3e17_law lin3e19_can lin3e221_loop lin3e222_guard lin3e222_pair lin3e224_class lin3e308_factor lin3e308_gate lin3e35_cst lin3e35_kap lin3e368_origin lin3e37_lean lin3e38_lvk lin3e38_sz lin3e39_sz lin3e42_fast lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e701_range lin3e707_token lin3e722_gap lin3e772_index lin3e774_residue lin3e775_bill lin3e775_seed lin3e775_walk lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e9_unit lin3f14_gap lin3v04_band lin3v08_short lin3w58_band lin3w58_tight lin3w59_price lin3w59_word lin3xs6_z_w59_word lin3w58_rest lin3w60_band lin3w59_read lin3xs6_z_w59_read lin3w59_bridge lin3xs6_z_w59_bridge lin3xg0_room lin3xs6_z_xg0_room.
From L3 Require Import lin3e17_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e774_residue lin3e775_seed lin3e772_index lin3e38_sz lin3e35_kap lin3e92_inv lin3e701_range lin3e775_bill lin3e775_walk lin3e37_lean lin3e17_law lin3e35_cst lin3e83_law lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e35_kap lin3e38_sz lin3e38_lvk lin3e35_cst lin3e37_lean lin3e9_unit lin3e707_token lin3e722_gap lin3f14_gap lin3e222_guard lin3e222_pair lin3e92_inv lin3e92_crossz lin3e42_fast lin3e308_gate lin3e701_range lin3e93_sweep.
From L3 Require Import lin3xg0_rest.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e570_row.rowIn.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Open Scope Z_scope.
Theorem room_collide n q : (7<=lin3e221_loop.level n)%nat -> roomFour (lin3e221_loop.level n) q -> lin3xs6_z_w59_word.collideAt n q.
Proof.
 intros K H G0 RP _. destruct (room_rest n q K H) as (M & B1 & B2). cbv zeta in B1,B2.
 assert (E:p4 (2*PK (lin3e221_loop.level n))=4^Z.of_nat (PK (lin3e221_loop.level n))*4^Z.of_nat (PK (lin3e221_loop.level n))) by (rewrite p4_eq,<-Z.pow_add_r by lia;f_equal;lia).
 assert (Pp:0<4^Z.of_nat (PK (lin3e221_loop.level n))*4^Z.of_nat (PK (lin3e221_loop.level n))) by (apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;lia).
 rewrite E in B1,B2. apply lin3xs6_z_xg0_room.collide_from_room;[lia|exact M| |exact RP]. cbv zeta. clear - B1 B2 Pp. lia.
Qed.
Theorem gap_facts n q : let k:=lin3e221_loop.level n in (7<=k)%nat -> gapFour k q ->
 lin3e699_guard.lastTurn k=q /\ lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour /\ lin3w59_read.switchBand k q /\ lin3xs6_z_w59_word.collideAt n q.
Proof.
 intros k K H.
 assert (P:0<2^pK k) by (apply Z.pow_pos_nonneg;[lia|unfold pK;lia]).
 assert (L:lin3e699_guard.lastTurn k=q) by (destruct H as [H|H];[exact (lin3w58_rest.tight_date k q K H)|exact (room_date k q K H)]).
 split;[exact L|]. split;[destruct H as [H|H];[exact (lin3w58_rest.tight_stop k q H)|exact (room_stop k q H)]|]. split.
 - rewrite <-L. apply (lin3w60_band.switch_band k K). rewrite L. unfold lin3w60_band.switchFour. cbv zeta.
   destruct H as [H|H];[unfold lin3w58_rest.tightFour in H|unfold roomFour in H];cbv zeta in H;clear - H P;lia.
 - destruct H as [H|H];[exact (lin3xs6_z_w59_bridge.collide_at n q (lin3w58_rest.tight_at n q K H))|exact (room_collide n q K H)].
Qed.
