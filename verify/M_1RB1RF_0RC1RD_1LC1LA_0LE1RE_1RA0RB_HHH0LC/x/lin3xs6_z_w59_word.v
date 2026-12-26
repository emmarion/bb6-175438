(* lin3xs6_z_w59_word: lin3w59_word WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w59_word. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e137_cnt lin3e20_zone lin3e221_loop lin3e222_pair lin3e223_cycle lin3e223_place lin3e223_token lin3e35_kap lin3e368_origin lin3e456_mar lin3e51_wakef lin3e700_space lin3e705_end lin3e705_gate lin3e707_token lin3e707_train lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e775_seed lin3e775_walk lin3e787_stop lin3e91_chain lin3e92_inv lin3e93_sweep lin3f15_child lin3i03_meter lin3i08_pass lin3xs6_z_i08_pass lin3i39_walk lin3xs6_z_i39_walk lin3m2_ahalf lin3r_rules lin3w59_pinchs lin3xs6_z_w59_pinchs lin3w59_tail.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3m2_ahalf lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e137_cnt lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e368_origin lin3e92_inv lin3e35_kap lin3e700_space lin3e705_end lin3e91_chain lin3e787_stop lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_token lin3e223_place lin3e20_zone lin3i03_meter lin3i39_walk lin3xs6_z_i39_walk lin3e51_wakef lin3e93_sweep lin3e705_gate lin3e222_pair.
From L3 Require Import lin3w59_word.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Notation rN := lin3e105_skel.rN.
Local Notation margin := lin3xs6_z_e714_reserve.margin.
Definition shortCollide ka (rest G0:nat) : Prop :=
 let Y:=p4 (upperP ka) in
 forall qe c s0, (c=0 \/ c=4) -> 66<=qe -> qe+4*PK ka+16<=lin3e707_train.ceiling ka ->
  margin 9 Y K1 0 qe c s0 ->
  exists ob len e, StepM s0 ob len e /\
   margin 9 Y KV 1 (qe+4*PK ka+10) (rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))) e /\
   forall X, ob X=WOv (2*PK ka+3) *> [S0]^^rest *> lin3e222_pair.olderGap ka G0 X.
Definition collideAt n q : Prop :=
 forall G0, lin3f15_child.rearPrice (level n) G0 ->
  rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK (level n)+3))=3 -> shortCollide (level n) (restOf n q) G0.
Theorem switch_pass_word n q rear src :
 let m:=S n in let k:=level n in let h:=tailPairs q in let u:=turnsLeft m h in let d:=3+2*(q+2) in
 Nat.even m=false -> leftCount m=2 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e787_stop.stopSpec k (20+8*(q+2)) d MergeFour -> 4<=u -> Nat.even u=false ->
 collideAt n q -> lin3w59_tail.switchSiteX n q rear src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (margin 9 (p4 (upperP k)) KV 1 (lin3e456_mar.sweep_size m+5*PK k+16+u*(PK k+3)+d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k h u d Ev Two Room Room2 Test U4 Ue Coll Site.
 unfold lin3w59_tail.switchSiteX in Site. cbv zeta in Site.
 destruct Site as (g & s & mm & Rt & Pay & G4 & GU & S4 & Sc0 & R0 & R3 & Gt & CD & RP & RN & HR & At).
 fold k d in Pay,G4,GU,S4,Sc0,R0,R3,Gt,CD,RP,RN,HR,At.
 set (G0:=cycleRear k (firstIndex false (18+4*q)) d (lowerGap k (firstIndex false (18+4*q)) d (bigToken s mm))) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 assert (Yp:(0<p4 (upperP k))%Z) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (Cap:(Z.of_N g<=64*p4 (upperP k))%Z) by lia.
 destruct (lin3xs6_z_w59_pinchs.met_switch_pinch n q (Fb1R m) g Rt src Ev Two Room Room2 Test U4 Pay Cap At)
   as (mid & qe & c & Run & Sz & (Q64 & Qc) & Cf & Cc & En1).
 fold m k h u in Sz,Qc,Cf,Cc,En1.
 rewrite Ue in En1. cbn [negb] in En1.
 assert (Rg:rN g=0).
 { unfold rN. assert (E0:(g mod 4=0)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod. exact G4. }
   rewrite E0. reflexivity. }
 rewrite Rg in Cc. change (4+0 mod 2) with 4 in Cc.
 assert (Ec:c=0 \/ c=4) by lia.
 pose proof (Coll G0 RP RN) as SC.
 set (Qe:=fun e:sst=>margin 9 (p4 (upperP k)) KV 1 (qe+4*PK k+10) 3 e).
 assert (St:forall s0,entryR 9 (p4 (upperP (S m+2))) true qe c s0 -> exists ob len e,StepM s0 ob len e /\ Qe e /\
   den Rt 0inf=ob (den O 0inf)).
 { intros s0 Me. change (S m+2) with k in Me. unfold entryR in Me.
   assert (Q66:66<=qe).
   { pose proof (lin3e707_token.large_scale k ltac:(unfold k,level;lia)) as LS.
     assert (Mu:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;lia).
     rewrite Sz. unfold PK in *. lia. }
   destruct (SC qe c s0 Ec Q66 Qc Me) as (ob & len & e & Stp & Mf & Ob).
   exists ob,len,e. split;[exact Stp|]. split;[fold k in Mf;rewrite RN in Mf;exact Mf|].
   rewrite HR,Ob. unfold restOf. fold k d. reflexivity. }
 destruct (met_step _ m _ Qe _ (den O) mid St En1) as (dst & R4 & Md).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R4)|].
 unfold Qe in Md.
 replace (lin3e456_mar.sweep_size m+5*PK k+16+u*(PK k+3)+d) with (qe+4*PK k+10)
   by (rewrite Sz;unfold tailWait,d;lia).
 exact Md.
Qed.
