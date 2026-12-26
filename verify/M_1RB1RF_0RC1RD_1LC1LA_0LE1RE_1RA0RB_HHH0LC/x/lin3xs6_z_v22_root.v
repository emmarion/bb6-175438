(* lin3xs6_z_v22_root: lin3v22_root WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v22_root. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e257_gate lin3e257_measured lin3e259_index lin3e38_lvl lin3e42_fast lin3e504_hist lin3e548_cut lin3e551_gap lin3e668_law lin3e671_law lin3e714_train lin3xs6_z_e714_train lin3e720_land lin3e722_price lin3e724_origin lin3e786_fields lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f31_ten lin3xs6_z_f31_ten lin3f54_fee lin3f79_base lin3f80_f54_fee lin3xs6_z_f80_f54_fee lin3i08_join lin3i20_kinds lin3v10_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e259_index lin3e548_cut.
From L3 Require Import lin3e720_land lin3e722_price lin3e724_origin lin3e551_gap lin3e668_law lin3e257_gate lin3e42_fast lin3e548_cut lin3e671_law lin3e504_hist lin3e38_lvl lin3e259_index.
From L3 Require Import lin3v22_root.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Theorem root_bottom_front k U mg fr' y e :
 let C:=rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> (C mod 4=0 /\ fr'=lin3f27_link.FE \/ C mod 4=1 /\ fr'=lin3f27_link.FV) ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+2) ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+3*P+12<=limit P ->
 lin3xs6_z_f27_link.frontAt mg P lin3f27_link.FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\
  lin3xs6_z_f27_link.frontAt (mg+1) (Pnx P) fr' y' e' /\ y<=y'<=y+3*P+9 /\
  den (lin3e786_fields.rootBottom k U) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Proof.
 intros C P K L12 Ph R0 R2 Q Lim A.
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (G:lin3f54_fee.botGuard2 P lin3f27_link.FE (slots k C) /\
   lin3f27_link.botMg (slots k C)=1%Z /\ lin3f27_link.botFront lin3f27_link.FE (slots k C)=fr').
 { destruct Ph as [[M ->]|[M ->]];[exact (root_guard_zero2 k C K F L12 M)|exact (root_guard_one2 k C K F L12 M)]. }
 destruct G as (Bg & Mg & Fr).
 destruct (lin3xs6_z_f80_f54_fee.bottom_link2 mg P lin3f27_link.FE (slots k C) y e R0 R2 ltac:(lia) Bg
   (lin3f31_ten.botRoom_weak P _ (y-Z.to_nat (mg-536870912)) ltac:(lia)) Lim A) as (obj & len & e' & y' & Run & End & W & Dn).
 rewrite Mg,Fr in End.
 exists obj,len,e',y'. split;[exact Run|]. split;[exact End|]. split;[clear -W;lia|].
 rewrite (lin3i08_join.bottom_slots k U). exact (Dn _).
Qed.
