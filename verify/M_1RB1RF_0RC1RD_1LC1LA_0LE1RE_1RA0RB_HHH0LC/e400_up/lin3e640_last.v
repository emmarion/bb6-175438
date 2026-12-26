From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e42_fast lin3e570_row lin3e583_four lin3e626_kind lin3e636_ports lin3e637_credit lin3e637_start lin3e640_stop lin3r_rules.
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
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3b2_rle.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports lin3e583_four.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e637_credit.
Local Open Scope nat_scope.
Local Opaque earlyCredit initialBill lin3e630_seed.fourFund lin3e635_stream.parent_age.
From L3 Require Import lin3e637_start.
Local Open Scope nat_scope.
Local Transparent lin3e635_stream.parent_age lin3e628_ratio.stableSize lin3e631_shape.evenReady.
Local Opaque lin3e631_shape.widthBudget payBand shifted shiftedDate.
Local Open Scope nat_scope.
Local Transparent shiftedDate.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.altitude lin3e584_plan.amount initialBill.
From L3 Require Import lin3e636_ports.
Local Open Scope nat_scope.
Local Transparent lin3e570_lift.emptySlots.
Local Opaque lin3e570_slots.sentAt lin3e570_slots.keptAt rowIn visits readyChild.
From L3 Require Import lin3e640_stop.
Local Open Scope nat_scope.
Local Transparent lin3e628_ratio.stableSize visits readyChild lin3e584_row.profile.
Local Opaque atTen lastPrices.
Definition edgeVisit d r h (A:visitState) s p c :=
 let q:=S (Pnx (dP d)) in
 exists rho v R dst w,rho<4 /\ payBand p q v /\
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 c -[tm]->+ dst /\ A R 10 w dst /\ atTen d r h v w.
Theorem terminal_row d r n D Q A s p b R t c :
 let P:=dP d in
 8<=P -> RegA P -> RegA (Pnx P) -> initialBill d r -> lastPrices d r 5 ->
 visits n D Q P (rowIn d r) 10 A ->
 readyChild d r s p b t -> suffix s p=den R 0inf -> A R 1 t c ->
 edgeVisit d r 5 A s p c.
Proof.
 intros P L G RC Bill F (Flat & Short & _) (Size & Slots) E Start.
 pose proof (proj1 Size) as St.
 destruct (take_short d r s p t A 10 R c L G ltac:(lia) Flat Short Bill St Slots E Start)
   as (rho & Rt & v & z & mid & Digit & Tail & Band & Empty & Run & Next).
 destruct (partial_block d r 5 p Rt v z mid A G RC ltac:(lia) eq_refl
    (proj1 (proj2 St)) (proj1 (proj2 (proj2 St))) Band F Empty Flat Next)
    as (dst & w & Move & End & Out).
 exists rho,v,Rt,dst,w. exact (conj Digit (conj Band (conj Tail
    (conj (progress_trans _ _ _ _ Run Move) (conj End Out))))).
Qed.
