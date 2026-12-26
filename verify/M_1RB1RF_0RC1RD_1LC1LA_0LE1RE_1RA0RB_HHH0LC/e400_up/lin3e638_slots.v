From L3 Require lin3e20_zone lin3e41_tow lin3e530_ledger lin3e544_head lin3e551_read lin3e558_quiet lin3e569_track lin3e570_row lin3e619_place lin3e619_short.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e540_touch.atDate lin3e525_bridge.freeAt rowIn.
From L3 Require Import lin3e558_quiet.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill.
From L3 Require Import lin3e619_place lin3e619_short lin3e544_head lin3e530_ledger lin3e551_read lin3e569_track.
Local Open Scope nat_scope.
Local Opaque lin3e583_four.initialBill.
Local Transparent rowIn.
Lemma armed_present d r u z :
 let g:=rowIn d r in let P:=dP d in
 armed d u (g 0) (g 1) (g 2) z ->
 present d r 2 (readyPair P (g 0) (g 1) u).
Proof.
 intros g P (_ & Seed & A & B & S0 & _).
 split.
 - split.
   + unfold readyPair. eexists. eexists. eexists. eexists. exists (@nil lev).
     split;[reflexivity|]. split;[exact (proj1 (budget_solid _ _ _ (proj1 S0)))|].
     split;[|split;[exact (le_S _ _ (le_n _))|exact (le_n _ )]].
     change ([g 1]=[tagged (dlam d) (dkap d) r 2 0]).
     rewrite (first_tagged _ _ _ (proj1 (proj2 (proj1 B))) 1). reflexivity.
   + unfold readyPair,exactCount. rewrite visible_row. reflexivity.
 - unfold readyPair. apply read_stock.
   exact (conj eq_refl (proj2 (arm_pair _ _ _ _ Seed A B))).
Qed.
