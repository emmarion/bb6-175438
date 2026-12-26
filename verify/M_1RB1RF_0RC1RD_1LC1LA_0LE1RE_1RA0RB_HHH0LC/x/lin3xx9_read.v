(* lin3xx9_read (stage lin3xx9): lin3xs6_z_x47_link.row_afterP FOR AT MOST u/2 MARKERS: one cell less of room above is enough (hi+P+2, not hi+P+3), so that the growth of the row plus its paid unit is exactly the row's growth from one date earlier.
   Proof: that of row_afterP. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e17_val lin3e20_zone lin3e223_place lin3e41_tow lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e717_paid lin3e718_object lin3e727_six lin3xs6_z_e727_six lin3e729_slots lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3r_rules lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3v13_scan lin3xs6_z_v13_scan lin3v13_slot lin3xs6_z_v13_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e41_tow lin3e51_sweepv lin3e223_place lin3e525_tick lin3e707_cost lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e716_iter lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e714_step lin3xs6_z_e714_step lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e718_object lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_slot lin3xs6_z_v13_slot lin3v13_scan lin3xs6_z_v13_scan lin3v13_link lin3xs6_z_v13_link lin3e727_six lin3xs6_z_e727_six lin3e718_object.
From L3 Require Import lin3x47_link.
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
Local Transparent rearAfter savedCount.
Local Notation endBounds := lin3e717_paid.endBounds.
From L3 Require Import lin3xs6_z_x47_link.
Theorem row_afterPh mg d r u h m v g fr lo hi q s :
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rowGuardV mg d r u h m v (fr,3) lo (hi+P+2) -> (forall y,y<=limit P -> endBounds P y g) ->
 u<m -> h<=u/2 -> lo<=q<=hi -> fr<>FV ->
 frontS mg P fr (q+c) s ->
 exists obj len e q',StepM s obj len e /\
  stateG (mg+1) (Pnx P) (botG (FE,3) v) q' e /\
  q<=q'+1 /\ q'<=q+growP d r u h m /\ q+(m-u)*(P+3)<=q'+1 /\
  forall T,den (rearAfter d r u h t (trailRuns [sixGap P] (runsA P (Some g) (slotRuns P v T)))) 0inf=obj (den T 0inf).
Proof.
 intros P t0 c0 G EB Um Hh Q Nf H. unfold rowGuardV,rowGrow,growP,midG in *. cbv zeta in G. fold P in G|-*.
 subst c0. subst t0.
 destruct (m-u) as [|a] eqn:Et;[lia|].
 assert (Es:savedCount d r u (u/2) (S a)=savedCount d r u h (S a)) by reflexivity.
 rewrite Es in G|-*.
 remember (savedCount d r u h (S a)) as c eqn:Ec.
 destruct G as (R0 & R0' & L & Ok & Gd & [Len Tg] & Gk & Nv & Bg & Lo & Hi).
 assert (Ag:gapsG (fr,3) c=(fr,3)) by (destruct c;[reflexivity|];destruct fr;[reflexivity|reflexivity|congruence]).
 rewrite Ag in *.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 specialize (Ok ltac:(lia)).
 set (fb:=match fr with F1=>true | _=>false end).
 assert (M1':funding mg fb P (q+c) 3 s).
 { unfold fb,frontS,funding in *. destruct fr;[exact H|exact H|congruence]. }
 destruct (rewind_v d r u Ok mg u h (S a) R1 (le_n u) Gd fb (q+c) s ltac:(unfold Pnx in Lo;lia)
   ltac:(fold P;lia) M1') as (o2 & l2 & e2 & y & Run2 & M2 & Sz & D2).
 fold P in Sz. rewrite <-Ec in Sz.
 destruct (bottom_paid mg P v g y e2 _ R0 R0' L Bg (EB (y+P+1) ltac:(lia)) ltac:(lia) ltac:(lia) M2)
   as (o & l & e & q' & Run & M & W1 & W2 & D).
 do 3 eexists. exists q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run2 Run)|].
 split;[exact M|]. split;[lia|]. split;[lia|]. split;[lia|].
 intro T. rewrite D2,D. reflexivity.
Qed.
