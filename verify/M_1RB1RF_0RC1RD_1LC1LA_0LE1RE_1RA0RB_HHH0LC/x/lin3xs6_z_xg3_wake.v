(* lin3xs6_z_xg3_wake: lin3xg3_wake WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xg3_wake. *)
From L3 Require lin3e134_tok lin3e221_blocks lin3e224_class lin3e257_budget lin3e308_gate lin3e308_test lin3e395_band lin3e787_stop lin3f27_link lin3xs6_z_f27_link lin3h92_meter lin3h94_tail lin3v04_band lin3v20_room lin3v20_tail4 lin3x03_tape lin3xs6_z_x03_tape lin3x07_site lin3xs6_z_x07_site lin3x07_sser lin3x07_ssite lin3x07_strail lin3xs6_z_x07_strail.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
From L3 Require lin3i03_meter lin3x07_short lin3xs6_z_x07_short lin3x07_four lin3xs6_z_x07_four lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_train lin3e707_token lin3e105_skel lin3e51_wakef lin3e701_range lin3e699_pin lin3e222_pair lin3f15_child lin3i03_meter lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3w59_word lin3xs6_z_w59_word lin3x07_ffold lin3xs6_z_x07_ffold lin3e20_zone lin3xg3_ser lin3xg3_tail lin3xg3_room lin3xs6_z_xg3_room.
From L3 Require Import lin3r_rules lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e20_zone lin3e223_place lin3e93_sweep.
From L3 Require Import lin3xg3_wake.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Open Scope nat_scope.
Section Switch.
Variables (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S (S (S kk)))).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) hh).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Local Notation XX := (4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka))%Z.
Definition switchCell : Prop := lin3e699_pin.fourthFailure ka jj dd /\
 (421*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (jj+6) (2+S (S dd))<=472*4^Z.of_nat (PK ka))%Z.
Definition roomCell : Prop := lin3xg3_tail.restG ka jj dd mod 4=3 /\ (44*XX<=Z.of_nat (lin3xg3_tail.restG ka jj dd)<=200*XX)%Z.
Theorem pass_switchF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> switchCell -> roomCell -> Nat.even u4=true ->
 lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.FV (lin3xs6_z_x07_short.qeShort n).
Proof.
 intros Irr K9 FD (Fail & Band) (R3 & Rb) Ue FbN Rr c Bs.
 assert (K:3<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & _).
 destruct (lin3xg3_tail.tail_switchO true n FbN QL Rr c FD Room2 Fit Fail Band Bs)
   as (g & G0 & Rt & mid & Run & Pay & G4 & Cap & RP & RN & HR & At).
 destruct Fail as (_ & _ & _ & En & NoPay).
 destruct (lin3xg3_ser.series_switchO true n QL g FD Room2 En NoPay Pay) as ((Ser & _ & Sm & _) & (_ & Xa & _ & _) & _).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 pose proof (lin3xs6_z_x07_four.turns_four n Irr K9) as U4.
 assert (Eu:u2=u4+2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L4).
   destruct (lin3h94_tail.turns_specO true (S n) (S (S kk)) ltac:(clear - Room2;lia)) as (_ & L2).
   rewrite Lc in L2,L4. clear - L2 L4 U4. lia. }
 destruct (lin3xs6_z_x07_ffold.fold_enteredO true n FbN hh _ (S (S (S dd))) g Rt mid Ev Lc Ser Sm Xa N0 U4 Pay Cap At)
   as (mid2 & qe & c' & Run2 & Sz & (Q64 & Qc) & _ & Cc & Et).
 rewrite Ue in Et.
 assert (Rg:lin3e105_skel.rN g=0).
 { unfold lin3e105_skel.rN. assert (E0:(g mod 4=0)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod. exact G4. }
   rewrite E0. reflexivity. }
 rewrite Rg in Cc. change (4+0 mod 2) with 4 in Cc.
 pose proof (lin3xs6_z_xg3_room.collide_from_room ka (lin3xg3_tail.restG ka jj dd) G0 K R3 Rb RP) as SC.
 assert (Q66:66<=qe).
 { pose proof (proj1 (lin3e707_token.large_scale ka K)) as LS. revert Sz LS. unfold PK. generalize (u4*(2*P0K ka+2+3)) dd. generalize (P0K ka). clear. intros. lia. }
 set (Qe:=fun e=>lin3xs6_z_e714_reserve.margin 9 (p4 (upperP ka)) lin3e93_sweep.KV 1 (qe+4*PK ka+10) 3 e).
 assert (St:forall s0,lin3xs6_z_i39_walk.entryR 9 (p4 (upperP (S (S n)+2))) true qe c' s0 -> exists ob len e,lin3i03_meter.StepM s0 ob len e /\ Qe e /\
   den Rt 0inf=ob (den Rr 0inf)).
 { intros s0 Me. change (S (S n)+2) with ka in Me.
   destruct (SC qe c' s0 Cc Q66 Qc Me) as (ob & len & e & Stp & Mf & Ob).
   exists ob,len,e. split;[exact Stp|]. split;[rewrite RN in Mf;exact Mf|]. rewrite HR,Ob. reflexivity. }
 destruct (lin3i03_meter.met_step _ (S n) _ Qe _ (den Rr) mid2 St Et) as (dst & R4 & Md).
 exists dst,3. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run Run2) R4)|]. split;[left;reflexivity|].
 replace (lin3xs6_z_x07_short.qeShort n+lin3x03_tape.slack lin3f27_link.FV) with (qe+4*PK ka+10);[exact Md|].
 unfold lin3xs6_z_x07_short.qeShort. cbn [lin3x03_tape.slack]. rewrite Eu,Nat.mul_add_distr_r. revert Sz. generalize (u4*(PK ka+3)) dd (PK ka). clear. intros. lia.
Qed.
End Switch.
