From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e42_fast lin3e521_scale lin3e525_bridge lin3e540_touch lin3e582_flow lin3e583_pass lin3e615_edit lin3e626_kind lin3e627_arrive lin3e628_ratio lin3e631_shape lin3e634_pass lin3e635_stream lin3e91_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e540_touch lin3e582_flow lin3e91_chain lin3e628_ratio.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e525_bridge lin3e615_edit lin3e20_zone lin3e42_fast lin3b2_rle lin3e631_shape lin3e521_scale.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size atDate freeAt lin3e529_join.newRows stableSize.
From L3 Require Import lin3e634_pass lin3e583_pass.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall paidRows evenReady.
From L3 Require Import lin3e627_arrive lin3e635_stream.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt atDate freeAt lin3e578_head.rootCall lin3e570_row.rowIn marked lin3e634_seed.next_input beside lin3e570_lift.emptySlots.
Definition visitState := list run -> nat -> list lev -> state * (side * sym * Stream sym) -> Prop.
Definition flatVisits P g m (A:visitState) :=
 forall R j t c q a p w, j+q<=m -> 0<q -> A R j t c ->
 routeActions P g j q a p t a p w ->
 exists dst,c -[tm]->+ dst /\ A R (j+q) w dst.
Definition shortVisits P (g:nat->Z) m (A:visitState) :=
 forall R j t c w C h s p, let q:=S (Pnx C) in
 S j<=m -> RegA C -> stableSize s p q -> suffix s p=den R 0inf -> A R j t c ->
 routeAt P (g j) true (dbHeight C h) t false (dvHeight C h) w ->
 exists rho Rt v dst,rho<4 /\ suffix (nextKind s rho) (nextSize s p q rho)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\ A Rt (S j) (paidRows v w) dst.
Definition markerVisits P (g:nat->Z) m (A:visitState) :=
 forall R j t c w C y u s p, let q:=PEof C in
 S j<=m -> evenReady s p q -> suffix s p=den R 0inf -> A R j t c ->
 marked P (g j) t C y u w ->
 exists Rt v dst,suffix (evenKind s) (evenWidth s p q)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\ A Rt (S j) (paidRows v w) dst.
Definition enterVisits n D (Q:nat->nat) P (g:nat->Z) m (A:visitState) :=
 forall R j t c, S j<=m -> A R j t c ->
 exists dst z,c -[tm]->* dst /\ freeAt n (Fb1R (S n)) R (Q j) z dst /\
 transfers D (upperP (level n)) (atDate (level n) (Q j)) z P (g j) t.
Definition visits n D Q P g m A :=
 flatVisits P g m A /\ shortVisits P g m A /\ markerVisits P g m A /\ enterVisits n D Q P g m A.
Definition shifted (A:visitState) d r h : visitState :=
 fun R j t c => exists z,beside d r h j z t /\ A R (parent_age h j) z c.
Definition shiftedDate (Q:nat->nat) h j := Q (parent_age h j+3).
