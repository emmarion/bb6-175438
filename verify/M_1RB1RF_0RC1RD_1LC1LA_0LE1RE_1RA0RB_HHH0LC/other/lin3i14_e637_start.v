From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e42_fast lin3e521_scale lin3e570_lift lin3e570_row lin3e583_four lin3e583_pass lin3e615_edit lin3e626_kind lin3e628_ratio lin3e630_paid lin3e636_ports lin3e637_credit lin3e637_plan lin3i14_e626_kind lin3i14_e636_ports lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e628_ratio.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e615_edit lin3e20_zone lin3e41_tow lin3e42_fast lin3b2_rle lin3e521_scale.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows stableSize.
From L3 Require Import lin3e570_row lin3e570_lift lin3e583_pass.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall paidRows lin3e631_shape.evenReady.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside emptySlots.
From L3 Require Import lin3e636_ports lin3i14_e636_ports lin3e583_four.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e288_reserve.save.
From L3 Require Import lin3e637_credit lin3e637_plan lin3e630_paid.
Local Open Scope nat_scope.
Local Opaque earlyCredit lin3e630_seed.fourFund lin3e635_stream.parent_age.
Theorem take_short d r s p t A m R c :
 let P:=dP d in let q:=S (Pnx P) in
 8<=P -> RegA P -> 5<=m ->
 flatVisits P (rowIn d r) m A -> shortVisits P (rowIn d r) m A ->
 initialBill d r -> stableSize s p q ->
 (exists y,earlyCredit P y /\ emptySlots d r 1 (N.of_nat y) t []) ->
 suffix s p=den R 0inf -> A R 1 t c ->
 exists rho Rt v w dst, rho<4 /\ suffix (nextKind s rho) (nextSize s p q rho)=den Rt 0inf /\
 payBand p q v /\ emptySlots d r 5 (N.of_nat v) w [] /\ c -[tm]->+ dst /\ A Rt 5 w dst.
Proof.
 intros P q Size G L Flat Short Bill Cost (y & Credit & Empty) E Start.
 assert (Sp:spacing P (P+2)) by (unfold spacing,PEof;lia).
 destruct (early_short d r (P+2) y t ltac:(unfold P in *;lia) G Sp Bill Credit Empty)
   as (z & w & Run & H & Plan & Obs & Non & T).
 destruct (Flat R 1 t c 3 true (dbHeight P (P+2)) z ltac:(lia) ltac:(lia)
   Start (route_include _ _ _ _ _ _ _ _ _ _ Run)) as (mid & Move & First).
 destruct (Short R 4 z mid w P (P+2) s p L G Cost E First Plan)
   as (rho & Rt & v & dst & Digit & Tail & Band & Back & End).
 exists rho,Rt,v,(paidRows v w),dst. refine (conj Digit (conj Tail (conj Band
    (conj _ (conj (progress_trans _ _ _ _ Move Back) End))))).
 unfold initialBill in Bill. destruct Bill as [F _]. exact (after_payment d r 5 z w v p G (proj1 (proj1 (F 1 ltac:(lia))))
   eq_refl H Obs T Band).
Qed.
