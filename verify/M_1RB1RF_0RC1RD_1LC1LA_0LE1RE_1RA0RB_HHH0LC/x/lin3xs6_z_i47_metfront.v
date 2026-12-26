(* lin3xs6_z_i47_metfront: lin3i47_metfront WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i47_metfront. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e37_lean lin3e456_mar lin3e700_space lin3e705_end lin3e705_gate lin3e707_token lin3e707_train lin3e710_exact lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e93_sweep lin3e96_ind lin3f01_trail lin3f16_older lin3xs6_z_f16_older lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i39_rows lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3i45_ascent lin3i47_met lin3xs6_z_i47_met lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e96_ind lin3f01_trail lin3e93_sweep.
From L3 Require Import lin3e331_unit lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e223_place lin3e20_zone lin3e456_mar lin3e705_end lin3f01_trail lin3e96_ind lin3f27_link lin3xs6_z_f27_link lin3e93_sweep lin3h97_link lin3xs6_z_h97_link lin3f16_older lin3xs6_z_f16_older lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3i39_rows lin3e700_space lin3e705_gate lin3e710_exact lin3i45_ascent lin3i03_meter lin3i47_met lin3xs6_z_i47_met.
From L3 Require Import lin3i47_metfront.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem met_entered_any M m b q c gs (R:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in
 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 (c=3 \/ gs<>[]) ->
 lin3xs6_z_i44_pass.enteredM M m b q c (trailRuns gs R) src ->
 exists dst,src -[tm]->* dst /\ metAt M m (frontS 9 P (entryFront b) (q+length gs)) (den R) dst.
Proof.
 intros P P0 F Q Lim Cc En.
 refine (met_step M m _ _ _ (den R) src _ En).
 intros e Me.
 assert (M0:lin3xs6_z_e714_reserve.margin 9 (p4 P) (fK (entryFront b)) (sH (entryFront b)) q c e).
 { unfold lin3xs6_z_i39_walk.entryR in Me. fold P in Me. destruct b;exact Me. }
 assert (J:fK (entryFront b)<>KV) by (destruct b;discriminate).
 assert (Tr:exists d,vtrain e gs=Some d /\
   lin3xs6_z_e714_reserve.margin 9 (p4 P) (fK (entryFront b)) (sH (entryFront b)) (q+length gs) 3 d).
 { destruct Cc as [->|Ne].
   - exact (tagged_train 9 P _ _ gs ltac:(lia) P0 J F q e Q Lim M0).
   - destruct gs as [|g gs];[congruence|]. inversion F as [|? ? [X Tg] F'];subst. cbn [length] in Lim.
     destruct (scale_marker 9 P _ _ q c e g ltac:(lia) P0 ltac:(lia) J M0 X) as (a & E & A).
     rewrite Tg in A.
     destruct (tagged_train 9 P _ _ gs ltac:(lia) P0 J F' (S q) a ltac:(lia) ltac:(lia) A) as (d & V & D).
     exists d. cbn [vtrain length]. rewrite E. split;[exact V|].
     replace (q+S (length gs)) with (S q+length gs) by lia. exact D. }
 destruct Tr as (d & V & Md).
 do 2 eexists. exists d. split;[exact (trainM_ok _ _ _ V)|]. split;[exact Md|].
 rewrite trailRuns_den,markers. reflexivity.
Qed.
Theorem met_wide_front n q Fb gs T src :
 let m:=S n in let k:=level n in let u:=turnsLeft m (tailPairs q) in
 let b:=negb (Nat.even u) in let g:=externalGap k q in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 wideLift k (20+8*(q+2)) (3+2*(q+2)) -> 4<=u -> (L6K k<=g)%N ->
 Forall (taggedGap (upperP k)) gs -> gs<>[] -> length gs<=lin3e707_train.ceiling k ->
 tailAt n (Lres m Fb) (tailPairs q) (tailBase k q) (tailWait q) g (trailRuns gs T) src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m Fb) m (frontS 9 (upperP k) (entryFront b)
   (sweep_size m+PK k+3+u*(PK k+3)+tailWait q+length gs)) (den T) dst.
Proof.
 intros m k u b g Ev Two Room Room2 Lift U4 Pay Tg Ne Len Start.
 destruct (met_wide_trail n q Fb _ src Ev Two Room Room2 Lift U4 Pay Start)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & _ & _ & En).
 fold m k u b in Sz,Qc,En.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (proj1 (lin3e707_token.large_scale k K)) as Big.
 assert (P0:128<=upperP (S m+2)).
 { change (S m+2) with k. unfold upperP,Pnx,PK. lia. }
 assert (Lim:2*lin3e707_train.ceiling k<=limit (upperP (S m+2))).
 { change (S m+2) with k. unfold lin3e707_train.ceiling,limit,upperP,Pnx,PK.
   pose proof (Nat.pow_le_mono_l (2*(4*P0K k+16)) (4*(4*(2*P0K k+2)+8)+16) 2 ltac:(lia)) as H.
   rewrite !Nat.pow_2_r in *. lia. }
 change (upperP k) with (upperP (S m+2)) in Tg.
 destruct (met_entered_any _ m b qe c gs T mid P0 Tg Q64 ltac:(lia) (or_intror Ne) En) as (dst & Go & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run Go)|].
 rewrite <-Sz. exact At.
Qed.
