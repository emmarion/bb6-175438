From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e257_forget lin3e306_gap lin3e41_tow lin3e42_fast lin3e525_tick lin3e536_flow lin3e551_read lin3e570_lift lin3e570_row lin3e570_slots lin3e572_start lin3e583_pass lin3e626_kind lin3e630_seed lin3e636_ports lin3e640_quiet lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row lin3e570_lift lin3e570_slots lin3e630_seed lin3e572_start lin3e536_flow lin3e306_gap lin3e525_tick lin3e583_pass.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside emptySlots.
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Opaque fourFund lin3e635_stream.parent_age.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget payBand shifted shiftedDate.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
From L3 Require Import lin3e551_read.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount.
From L3 Require Import lin3e257_forget lin3e636_ports.
Local Open Scope nat_scope.
Local Transparent emptySlots.
Local Opaque sentAt keptAt rowIn visits.
From L3 Require Import lin3e640_quiet.
Local Open Scope nat_scope.
Definition atTen d r h v z :=
 let C:=Pnx (dP d) in let u:=sentAt d r h (N.of_nat v) in
 present d r 10 z /\ phaseR (visible z)=6-h /\ List.tl z=singleton C u /\
 narrowSeed C u /\ short_gap C u /\ (forall x t, ~Rise C x (singleton C u) t).
Definition lastPrices d r h :=
 fourFund d r h /\ forall i,h+4<=i<10 -> rowFund d r i.
Theorem partial_block d r h p R v z c A :
 let P:=dP d in let C:=Pnx P in
 RegA P -> RegA C -> 3<=h<=5 -> h mod 2=1 ->
 20<=p -> p+6<=S C -> payBand p (S C) v -> lastPrices d r h ->
 emptySlots d r h (N.of_nat v) z [] ->
 flatVisits P (rowIn d r) 10 A -> A R h z c ->
 exists dst w,c -[tm]->+ dst /\ A R 10 w dst /\ atTen d r h v w.
Proof.
 intros P C RP RC H M U L Band [F B] E Flat Start.
 destruct (paid_block d r h v p z RP RC U L Band F M E)
    as (s & First & (P0 & Vis & Tl) & Seed & Gap & Fail).
 assert (J:phaseR (visible s)=0) by (rewrite Vis;reflexivity).
 destruct (quiet_steps d r (h+4) (6-h) s (fun i I=>B i ltac:(lia)) P0 ltac:(lia))
   as (w & Rest & Out & T & Phase).
 pose proof (route_join _ _ _ 4 (6-h) _ _ _ _ _ _ _ _ _ First Rest) as Run.
 destruct (Flat R h z c (4+(6-h)) false 0 w ltac:(lia) ltac:(lia) Start Run) as (dst & Move & End).
 replace (h+4+(6-h)) with 10 in Out by lia.
 replace (h+(4+(6-h))) with 10 in End by lia.
 rewrite J,Nat.add_0_l in Phase.
 exists dst,w. exact (conj Move (conj End (conj Out
    (conj Phase (conj (eq_trans T Tl) (conj Seed (conj Gap Fail))))))).
Qed.
