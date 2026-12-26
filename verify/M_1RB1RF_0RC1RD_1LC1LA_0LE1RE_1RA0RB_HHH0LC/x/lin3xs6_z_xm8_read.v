(* lin3xs6_z_xm8_read: lin3xm8_read WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xm8_read. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e323_base lin3e331_unit lin3e35_kap lin3e456_mar lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e707_train lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f27_link lin3xs6_z_f27_link lin3h96_walk lin3xs6_z_h96_walk lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i05_law lin3i05_turn lin3xs6_z_i05_turn lin3i08_pass lin3xs6_z_i08_pass lin3r_rules.
From L3 Require lin3e36_res lin3f01_enter lin3v21_fser lin3xm8_site lin3xm8_pass lin3xs6_z_xm8_pass lin3i08_root lin3xs6_z_i08_root.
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
From L3 Require Import lin3e227_relay lin3e712_rest lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3e707_token lin3e707_train lin3f10_guard lin3xs6_z_f10_guard lin3e714_train lin3xs6_z_e714_train lin3e707_cost lin3e715_saved lin3e331_unit lin3e712_rest lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e20_zone lin3e223_place lin3h96_walk lin3xs6_z_h96_walk lin3e456_mar lin3e705_end lin3f01_site lin3f01_guard lin3e787_stop lin3e700_space lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3i05_turn lin3xs6_z_i05_turn lin3i05_law lin3i03_meter lin3i03_front lin3xs6_z_i03_front lin3i08_pass lin3xs6_z_i08_pass.
From L3 Require Import lin3i08_root lin3xs6_z_i08_root lin3e37_lean.
From L3 Require Import lin3xm8_read.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Local Open Scope nat_scope.
Theorem two_reading_any n q rear src :
 let m:=S n in let k:=level n in let t:=S (3+2*(q+2)) in
 let u:=turnsLeft m (S (18+4*q)) in let gs:=previousGaps k q in
 k mod 4=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> lin3xm8_site.twoRoom n q ->
 (p4 (P0K k)<=Z.of_N (lin3v21_fser.leanGap k (lin3e36_res.i0K k+(lin3f01_enter.trailIndex k (S (18+4*q))-2)) t (L6K k)))%Z ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) ->
 4<=u ->
 Forall (taggedGap (upperP k)) gs -> length gs<=lin3e707_train.ceiling k ->
 gs<>[] ->
 tailSite n q rear CrossTwo src ->
 exists dst qq,src -[tm]->+ dst /\
  qq+1=sweep_size m+2*PK k+6+u*(PK k+3)+t+length gs /\
  metAt (startMeter m (Fb1R m)) m (lin3xs6_z_h97_link.frontS 9 (upperP k) lin3f27_link.FE qq) (den rear) dst.
Proof.
 intros m k t u gs K4 Room Room2 Stop Ar Lr Gt En U4 Tg Len Ne Site.
 destruct Site as (h & a & t' & g0 & R & TD & _ & At).
 destruct (two_left n K4) as (Ev & Two). fold m in Ev,Two.
 pose proof TD as (Ea & s & mm & _ & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & _).
 subst h t'. fold k in Ea.
 rewrite <-Ea in Lr.
 destruct (lin3xs6_z_xm8_pass.two_pass_any n q rear (Fb1R m) _ a _ g0 R src Ev Two Room Room2 Stop Ar Lr Gt En U4 TD At) as (b & dst & qq & Run & Sz & (Q64 & Qc) & Pa).
 fold m k t u gs in Sz,Pa,Qc.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (proj1 (lin3e707_token.large_scale k K)) as Big.
 assert (P0:128<=upperP (S m+2)).
 { change (S m+2) with k. unfold upperP,Pnx,PK. lia. }
 assert (Lim:2*lin3e707_train.ceiling k<=limit (upperP (S m+2))).
 { change (S m+2) with k. unfold lin3e707_train.ceiling,limit,upperP,Pnx,PK.
   pose proof (Nat.pow_le_mono_l (2*(4*P0K k+16)) (4*(4*(2*P0K k+2)+8)+16) 2 ltac:(lia)) as H.
   rewrite !Nat.pow_2_r in *. lia. }
 change (upperP k) with (upperP (S m+2)) in Tg.
 destruct b.
 - destruct (met_gaps _ m qq gs rear dst P0 Tg Q64 ltac:(lia) Pa) as (d2 & R2 & Pa2).
   exists d2,(qq+length gs). split;[exact (progress_evstep_trans _ _ _ _ Run R2)|].
   split;[lia|]. exact Pa2.
 - destruct gs as [|g gs'] eqn:Eg;[exfalso;exact (Ne eq_refl)|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
   destruct (met_turn _ m qq g gs' rear dst P0 Tg1 Q64 ltac:(lia) Pa) as (d1 & R1 & Pa1).
   destruct (met_gaps _ m qq gs' rear d1 P0 Tg2 Q64 ltac:(lia) Pa1) as (d2 & R2 & Pa2).
   exists d2,(qq+length gs'). split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   split;[lia|]. exact Pa2.
Qed.
