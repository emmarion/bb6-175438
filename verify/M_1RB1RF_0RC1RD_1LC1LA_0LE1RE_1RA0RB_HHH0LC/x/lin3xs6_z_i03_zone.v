(* lin3xs6_z_i03_zone: lin3i03_zone WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i03_zone. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e20_zone lin3e331_unit lin3e51_wakef lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f23_bottom lin3h100_zone lin3xs6_z_h100_zone lin3i03_meter.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e105_skel lin3e331_unit lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e51_wakef lin3f23_bottom lin3e93_sweep.
From L3 Require Import lin3h100_zone lin3xs6_z_h100_zone lin3i03_meter.
From L3 Require Import lin3i03_zone.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Lemma entry_pair r P gs y g q b s :
 let p:=2*P+3 in
 rOK r -> rOK (r+2) -> 128<=P -> Forall (between P P) gs ->
 between P (2*P+6) y -> (rN y=1 \/ rN y=3) -> bchk p g=true -> between P (Pnx P) (g-bneed p) ->
 64<=q -> Z.to_nat (r-536870912)+(P+40)<=q+length gs -> q+length gs+3*P+12<=limit P ->
 margin r (p4 P) K1 0 q b s ->
 exists obj len e,StepM s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 0 (q+length gs+3*P+9) (rN (g-bneed p)) e /\
  forall X,den (trailRuns (gs++[sixGap P]) (runsA P (Some y) (runsB P (Some g) X))) 0inf=obj (den X 0inf).
Proof.
 intros p R0 R2 L Gs Yb Yr Chk Wb Q Q2 U H.
 assert (R1:(1<=r)%Z) by (unfold rOK in R0;lia).
 destruct (wide_train r P P K1 0 gs R1 L (le_n _) ltac:(discriminate) Gs q b s Q ltac:(lia) H) as (d & b' & E & V).
 destruct (staged_pair r P (q+length gs) b' d y g R0 R2 L Q2 U Yb Yr Chk Wb V) as (a & e & O & It & End).
 do 2 eexists. exists e.
 split;[exact (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ E)
   (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (vitemVM_ok _ _ _ It)))|].
 split;[exact End|].
 intro X. rewrite trailRuns_cat,trailRuns_den,markers,(view_unit [sixGap P] P y _ ltac:(lia)),frozen_rear.
 reflexivity.
Qed.
