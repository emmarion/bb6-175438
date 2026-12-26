(* lin3xs6_z_f80_f23_bottom: lin3f80_f23_bottom WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f23_bottom. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e131_foldw lin3e136_foldv lin3e20_zone lin3e223_place lin3e668_law lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e716_fields lin3e786_fields lin3e786_switch lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_bottom lin3f23_read lin3xs6_z_f23_read lin3f23_slots lin3f79_base.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e223_place lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_fields lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e786_fields lin3e786_switch lin3e136_foldv lin3e131_foldw lin3f10_guard lin3xs6_z_f10_guard lin3f23_slots lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3f23_bottom.
From L3 Require Import lin3f80_f23_bottom.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Opaque lin3e505_pay.exitPay lin3e549_second.normalGap lin3e27_merge.OGc lin3e9_unit.KR finalCall lin3e557_fields.rootAge lin3e288_reserve.save.
Local Opaque largeGap lin3e720_law.merged lin3e720_land.slots secondOut.
Theorem second_bottom r X k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let p:=2*P+3 in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 7<=k -> 12<=C -> C mod 4=2 ->
 Z.to_nat (r-536870911)+(2*P+39)<=q -> q+p+1<=limit (2*P+1) ->
 margin r X KE 0 q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+p+3) 3 e /\
  den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P p R0 R2 X0 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 assert (Q1:q<=limit (2*P+1)) by (unfold p in Lim;lia).
 assert (Q2:S q+p<=limit (2*P+1)) by (unfold p in *;lia).
 destruct (second_facts k C q K F L12 H Q1) as (R & L & Gb & Gr & Pr & Rs).
 fold u P in Gb,Gr,Pr,Rs.
 destruct (merged_word P _ (S q+p) R L Pr Rs Q2) as (Chk & Gp & Rn).
 fold p in Chk,Gp,Rn.
 destruct (large_word r X P q s _ _ R0 R2 X0 L Q Lim Gb Gr Chk Gp A) as (a & e & Mk & It & End).
 fold p in End. rewrite Rn in End.
 assert (Mk':vitemV s (VW (WM (largeGap k u)))=Some a) by exact Mk.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[exact End|].
 unfold rootBottom. cbv zeta. fold C. rewrite (second_phase k C ltac:(lia) L12 H). fold u.
 unfold originalRear. fold P. cbn [runsA]. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
