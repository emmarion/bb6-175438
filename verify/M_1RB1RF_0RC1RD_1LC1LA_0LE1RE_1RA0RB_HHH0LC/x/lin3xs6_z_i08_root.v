(* lin3xs6_z_i08_root: lin3i08_root WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i08_root. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e323_base lin3e331_unit lin3e35_kap lin3e456_mar lin3e700_space lin3e705_end lin3e707_cost lin3e707_token lin3e707_train lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_guard lin3f01_site lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f27_link lin3xs6_z_f27_link lin3h96_walk lin3xs6_z_h96_walk lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i05_law lin3i05_turn lin3xs6_z_i05_turn lin3i08_pass lin3xs6_z_i08_pass lin3r_rules.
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
From L3 Require Import lin3i08_root.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Local Open Scope nat_scope.
Theorem met_site_pass n q rear src :
 let m:=S n in let k:=level n in let t:=S (3+2*(q+2)) in
 let u:=turnsLeft m (S (18+4*q)) in let b:=negb (Nat.even u) in
 k mod 4=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) ->
 4<=u ->
 tailSite n q rear CrossTwo src ->
 exists dst qq,src -[tm]->+ dst /\
  qq+(if b then 1 else 0)=sweep_size m+2*PK k+6+u*(PK k+3)+t /\
  64<=qq<=lin3e707_train.ceiling k /\
  passedM (startMeter m (Fb1R m)) m b qq 3 (trailRuns (previousGaps k q) rear) dst.
Proof.
 intros m k t u b K4 Room Room2 Stop Ar Gt En U4 (h & a & t' & g & R & TD & _ & At).
 destruct (two_left n K4) as (Ev & Two). fold m in Ev,Two.
 pose proof TD as (_ & s & mm & _ & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & _).
 subst h t'.
 exact (met_pair_pass n q rear (Fb1R m) _ a _ g R src Ev Two Room Room2 Stop Ar Gt En U4 TD At).
Qed.
Theorem met_turn M m q g gs (R:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in
 128<=P -> taggedGap P g -> 64<=q -> q<=limit P ->
 passedM M m false q 3 (trailRuns (g::gs) R) src ->
 exists dst,src -[tm]->* dst /\ passedM M m true q 3 (trailRuns gs R) dst.
Proof.
 intros P P0 ((Lo & Hi) & R3) Q Lim Pa. unfold passedM in *. fold P in Pa|-*.
 refine (met_step M m _ _ _ _ src _ Pa).
 intros e Me. unfold deadR in Me.
 assert (R9:rOK 9) by (unfold rOK;lia).
 pose proof (big_price P P0) as Y64.
 pose proof (small_cost P q P0 ltac:(unfold limit in Lim;lia)) as Sc.
 destruct (turn_v 9 (p4 P) 1 q e g R9 Y64 Q Me ltac:(lia) Hi) as (d & V & Md).
 rewrite R3 in Md.
 assert (V1:vtrain e [g]=Some d) by (cbn [vtrain];rewrite V;reflexivity).
 do 2 eexists. exists d. split;[exact (trainM_ok _ _ _ V1)|]. split;[exact Md|].
 rewrite trail_cons,trailRuns_den,markers. reflexivity.
Qed.
Theorem met_gaps M m q gs (R:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in
 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 passedM M m true q 3 (trailRuns gs R) src ->
 exists dst,src -[tm]->* dst /\ passedM M m true (q+length gs) 3 R dst.
Proof.
 intros P P0 F Q Lim Pa. unfold passedM in *. fold P in Pa|-*.
 refine (met_step M m _ _ _ _ src _ Pa).
 intros e Me. unfold deadR in Me.
 destruct (tagged_train 9 P KE 1 gs ltac:(lia) P0 ltac:(discriminate) F q e Q Lim Me) as (d & V & Md).
 do 2 eexists. exists d. split;[exact (trainM_ok _ _ _ V)|]. split;[exact Md|].
 rewrite trailRuns_den,markers. reflexivity.
Qed.
Theorem met_site_reading n q rear src :
 let m:=S n in let k:=level n in let t:=S (3+2*(q+2)) in
 let u:=turnsLeft m (S (18+4*q)) in let gs:=previousGaps k q in
 k mod 4=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) ->
 4<=u ->
 Forall (taggedGap (upperP k)) gs -> length gs<=lin3e707_train.ceiling k ->
 (Nat.even u=true -> gs<>[]) ->
 tailSite n q rear CrossTwo src ->
 exists dst qq,src -[tm]->+ dst /\
  qq+1=sweep_size m+2*PK k+6+u*(PK k+3)+t+length gs /\
  metAt (startMeter m (Fb1R m)) m (lin3xs6_z_h97_link.frontS 9 (upperP k) lin3f27_link.FE qq) (den rear) dst.
Proof.
 intros m k t u gs K4 Room Room2 Stop Ar Gt En U4 Tg Len Ne Site.
 destruct (met_site_pass n q rear src K4 Room Room2 Stop Ar Gt En U4 Site) as (dst & qq & Run & Sz & (Q64 & Qc) & Pa).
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
 destruct (Nat.even u) eqn:Eu;cbn [negb] in Sz,Pa.
 - destruct gs as [|g gs'] eqn:Eg;[exfalso;exact (Ne eq_refl eq_refl)|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
   destruct (met_turn _ m qq g gs' rear dst P0 Tg1 Q64 ltac:(lia) Pa) as (d1 & R1 & Pa1).
   destruct (met_gaps _ m qq gs' rear d1 P0 Tg2 Q64 ltac:(lia) Pa1) as (d2 & R2 & Pa2).
   exists d2,(qq+length gs'). split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   split;[lia|]. exact Pa2.
 - destruct (met_gaps _ m qq gs rear dst P0 Tg Q64 ltac:(lia) Pa) as (d2 & R2 & Pa2).
   exists d2,(qq+length gs). split;[exact (progress_evstep_trans _ _ _ _ Run R2)|].
   split;[lia|]. exact Pa2.
Qed.
