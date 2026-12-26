From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e257_gate lin3e257_measured lin3e259_index lin3e38_lvl lin3e42_fast lin3e504_hist lin3e548_cut lin3e551_gap lin3e668_law lin3e671_law lin3e714_train lin3e720_land lin3e722_price lin3e724_origin lin3e786_fields lin3e786_switch lin3f10_guard lin3f27_link lin3f31_ten lin3f54_fee lin3f79_base lin3f80_f54_fee lin3i08_join lin3i20_kinds lin3v10_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e259_index lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e720_land lin3e722_price lin3e724_origin lin3e551_gap lin3e668_law lin3e257_gate lin3e42_fast lin3e548_cut lin3e671_law lin3e504_hist lin3e38_lvl lin3e259_index.
Local Open Scope nat_scope.
Lemma root_guard_zero2 k C :
 7<=k -> firstOver k C -> 12<=C -> C mod 4=0 ->
 lin3f54_fee.botGuard2 (upperP k) lin3f27_link.FE (slots k C) /\
 lin3f27_link.botMg (slots k C)=1%Z /\ lin3f27_link.botFront lin3f27_link.FE (slots k C)=lin3f27_link.FE.
Proof.
 intros K F L M. rewrite (lin3i20_kinds.slots_zero k C L M). cbv zeta.
 set (u:=S (finalCall C)).
 assert (V:4*u+7<C).
 { unfold u,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 split;[|split;reflexivity].
 exact (lin3i20_kinds.rich_tagged _ _ (lin3e724_origin.return_price k C u K F V)).
Qed.
Lemma root_guard_one2 k C :
 7<=k -> firstOver k C -> 12<=C -> C mod 4=1 ->
 lin3f54_fee.botGuard2 (upperP k) lin3f27_link.FE (slots k C) /\
 lin3f27_link.botMg (slots k C)=1%Z /\ lin3f27_link.botFront lin3f27_link.FE (slots k C)=lin3f27_link.FV.
Proof.
 intros K F L M. rewrite (lin3v10_slot.slots_one k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+1=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 pose proof (regA_PL k 1 ltac:(lia)) as R.
 assert (E:earlyPrice (upperP k) (outR (lowD k 3) (lin3e504_hist.due k v) (markerAt 2 v))).
 { exact (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)). }
 pose proof (return_price k C u K F (proj2 V)) as Rt.
 pose proof (lin3i20_kinds.rich_tagged _ _ Rt) as T.
 destruct E as (X0 & X1 & _).
 destruct (lin3f54_fee.hold_fee (upperP k) _ _ (proj1 R) T X0 X1) as [Fee _].
 split;[|split;reflexivity].
 split;[discriminate|]. split;[reflexivity|exact Fee].
Qed.
Theorem root_bottom_front k U mg fr' y e :
 let C:=rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> (C mod 4=0 /\ fr'=lin3f27_link.FE \/ C mod 4=1 /\ fr'=lin3f27_link.FV) ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+2) ->
 Pnx P+36<=y -> y+3*P+12<=limit P ->
 lin3f27_link.frontAt mg P lin3f27_link.FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\
  lin3f27_link.frontAt (mg+1) (Pnx P) fr' y' e' /\ y<=y'<=y+3*P+9 /\
  den (lin3e786_fields.rootBottom k U) 0inf=obj (den (lin3e786_switch.secondOut k C U) 0inf).
Proof.
 intros C P K L12 Ph R0 R2 Q Lim A.
 pose proof (lin3e671_law.root_date k K) as F. fold C in F.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (G:lin3f54_fee.botGuard2 P lin3f27_link.FE (slots k C) /\
   lin3f27_link.botMg (slots k C)=1%Z /\ lin3f27_link.botFront lin3f27_link.FE (slots k C)=fr').
 { destruct Ph as [[M ->]|[M ->]];[exact (root_guard_zero2 k C K F L12 M)|exact (root_guard_one2 k C K F L12 M)]. }
 destruct G as (Bg & Mg & Fr).
 destruct (lin3f80_f54_fee.bottom_link2 mg P lin3f27_link.FE (slots k C) y e R0 R2 ltac:(lia) Bg
   (lin3f31_ten.botRoom_weak P _ y Q) Lim A) as (obj & len & e' & y' & Run & End & W & Dn).
 rewrite Mg,Fr in End.
 exists obj,len,e',y'. split;[exact Run|]. split;[exact End|]. split;[clear -W;lia|].
 rewrite (lin3i08_join.bottom_slots k U). exact (Dn _).
Qed.
