From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e42_fast lin3e520_gaps lin3e537_cross lin3e570_lift lin3e570_row lin3e570_slots lin3e572_start lin3e583_pass lin3e615_edit lin3e626_kind lin3e630_seed lin3e631_shape lin3e634_fresh lin3e634_gate lin3e634_pass lin3e634_seed lin3e635_ready lin3e635_stream lin3e636_ports lin3i14_e626_kind lin3i14_e636_ports lin3r_rules.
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
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e615_edit lin3e20_zone lin3e41_tow lin3e42_fast lin3b2_rle lin3e631_shape lin3e520_gaps.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e634_pass lin3e570_row lin3e570_lift lin3e570_slots lin3e630_seed lin3e572_start lin3e537_cross lin3e583_pass.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall paidRows evenReady.
From L3 Require Import lin3e635_stream lin3e635_ready lin3e634_gate lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn marked next_input beside emptySlots.
From L3 Require Import lin3e636_ports lin3i14_e636_ports.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e634_fresh lin3e520_gaps.
Local Open Scope nat_scope.
Local Transparent beside evenReady.
Local Opaque sentAt keptAt fourFund.
Local Transparent next_input.
Local Opaque sentAt keptAt.
Theorem take_marker d r h f s p t A m R c q0 v :
 let P:=dP d in let C:=Pnx P in let q:=S C in let e:=PEof C in
 RegA P -> dP f=C -> RegA C -> h+8<=m -> h mod 2=1 ->
 flatVisits P (rowIn d r) m A -> markerVisits P (rowIn d r) m A ->
 fourFund d r h -> fourFund d r (h+4) -> loneAdmission f (next_input d r h) ->
 20<=q0 -> q0+6<=q -> payBand q0 q v -> emptySlots d r h (N.of_nat v) t [] ->
 evenReady s p e -> suffix s p=den R 0inf -> A R h t c ->
 exists Rt y w dst,suffix (evenKind s) (evenWidth s p e)=den Rt 0inf /\
 payBand p e y /\ emptySlots f (next_input d r h) 1 (N.of_nat y) w [] /\
 c -[tm]->+ dst /\ shifted A d r h Rt 1 w dst.
Proof.
 intros P C q e RP J RC L M Flat Mark F F1 Price Min Top Band Slot Ready E Start.
 destruct (paid_block d r h v q0 t RP RC Min Top Band F M Slot)
    as (z & Run & Slots & _ & Gap & _).
 set (u:=sentAt d r h (N.of_nat v)). set (a:=next_input d r h).
 pose proof (leaf_marker f C a u J RC Price Gap) as Leaf.
 destruct (marked_four d r (h+4) (keptAt d r h) z C a u (singleton C u) (lin3e520_gaps.fresh 2)
   RP (odd_plus h M) (next_four d r h RP F F1) Slots Leaf)
   as (w & b & Actions & Step & Tl & Out).
 pose proof (route_join _ _ _ 4 3 _ _ _ _ _ _ _ _ _ Run Actions) as Path.
 destruct (Flat R h t c (4+3) false 0 b ltac:(lia) ltac:(lia) Start Path) as (mid & Move & Next).
 replace (h+(4+3)) with (h+4+3) in Next by lia.
 destruct (Mark R (h+4+3) b mid w C a u s p ltac:(lia) Ready E Next Step)
   as (Rt & y & dst & Tail & Pay & Back & End).
 exists Rt,y,(paidRows y (lin3e520_gaps.fresh 2)),dst.
 refine (conj Tail (conj Pay (conj _ (conj (progress_trans _ _ _ _ Move Back) _)))).
 - apply (marked_credit f a y p);[rewrite J;exact RC|exact Price| |rewrite J;exact Pay].
   pose proof (proj1 (proj2 Ready));lia.
 - exists (paidRows y w). unfold beside,parent_age.
   replace (h+4*1) with (h+4) by lia. replace (h+4+4) with (S (h+4+3)) in Out |- * by lia.
   exact (conj (replace_last _ _ _ _ _ _ y Out ltac:(discriminate)) End).
Qed.
