(* lin3xs6_z_i10_room: lin3i10_room WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i10_room. *)
From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e107_cfold lin3e111_marg lin3e133_foldv lin3e133_vlife lin3e44_reach lin3e471_margin lin3e471_wake lin3e626_kind lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e740_end lin3xs6_z_e740_end lin3e740_train lin3xs6_z_e740_train lin3e741_wake lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f44_endv lin3f44_vnil lin3h84_ice lin3xs6_z_h84_ice lin3k_phi.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e105_skel lin3e107_cfold lin3e111_marg lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e107_cfold lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e111_marg lin3e105_skel lin3e626_kind lin3e740_train lin3xs6_z_e740_train lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e740_train lin3xs6_z_e740_train.
From L3 Require Import lin3e741_wake lin3e471_wake lin3e471_margin lin3e740_train lin3xs6_z_e740_train lin3e740_end lin3xs6_z_e740_end lin3e714_train lin3xs6_z_e714_train lin3f10_guard lin3xs6_z_f10_guard lin3e626_kind lin3e133_vlife lin3e133_foldv lin3f44_vnil lin3e93_sweep.
From L3 Require Import lin3f44_endv lin3h84_ice lin3xs6_z_h84_ice.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3i10_room.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Theorem end_ice_cap r P y b p s R :
 rOK r -> 128<=p -> p+2<=P -> 66<=y -> y+p+5<=limit p ->
 suffix FrozenV p=den R 0inf -> margin r (p4 P) KE 1 y b s ->
 exists obj len h I b',StepOKC s obj len (KE,[h],y+p+3,I) /\ obj 0inf=den R 0inf /\
  h<=1 /\ margin r (p4 P) KE 1 (y+p+3) b' (KE,[h],y+p+3,I) /\
  finishPay P<=len /\ len<=8*Lp (S p)+4*S p+14+finishPay P.
Proof.
 intros R0 L LP Q U Tail H. pose proof R0 as [R1 _].
 assert (Room:trainRoom P y p) by (unfold trainRoom;lia).
 pose proof (wake_space _ _ _ Room) as [L0 U0].
 assert (Y:y+p+5<=limit P).
 { unfold limit in *. pose proof (Nat.pow_le_mono_l (4*p+16) (4*P+16) 2 ltac:(lia)). lia. }
 pose proof (big_price P ltac:(lia)) as Big.
 destruct (bounds_r r (p4 P) KE 1 y b s R0 Big ltac:(lia) H) as (m & M & B & C).
 destruct (fzV_fzW (S p) ltac:(lia)) as (YY & EY & FW).
 assert (Obj:forall g,fzW (S p) YY ([S0]^^g *> 0inf)=den R 0inf).
 { intro g. rewrite lin3e44_reach.zeros_blank,<-FW,<-Tail. reflexivity. }
 destruct s as [[[k hd] j] I]. destruct H as [(-> & Len & -> & _) _].
 unfold keep in C. cbn [isV] in C.
 destruct hd as [|h [|i l]];cbn [length] in Len;[lia| |lia].
 destruct (head_margin _ _ _ (S p) _ M B L0) as (H1 & Low & High & Cost & Next & Ratio).
 assert (F:margin r (p4 P) KE 0 (S y) 4 (woke y (S p) I)).
 { split.
   - unfold woke,fits. rewrite head_res. unfold new_res,bokP.
     destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
   - exists (frzM KE m (frzroom KE (S p))). split;[exact Next|].
     unfold keep,frzM in *. cbn [isV] in *.
     lin3xs6_rel.resc. }
 destruct (vtrain_ice r P (S y) p _ R0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F)
   as (d & h' & I' & b' & E & -> & Hh & Good).
 replace (S y+p+2) with (y+p+3) in * by lia.
 exists (fun rr => fzW (S p) YY ([S0]^^(NV (S p)+finishPay P) *> rr)),(length (fzWL (S p) YY (NV (S p)+finishPay P))).
 exists h',I',b'. split;[|split;[apply Obj|split;[exact Hh|split;[exact Good|
   rewrite (lin3e133_foldv.fzWL_len (S p) YY ltac:(lia) EY);lia]]]].
 apply (wakeV_join _ _ _ _ (woke y (S p) I));[|exact E].
 intros W G Rp.
 exact (counted_vhead (S p) YY ltac:(lia) EY y I h (finishPay P) H1 Low High Cost W G Rp).
Qed.
