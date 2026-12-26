From L3 Require lin3xu9_two lin3ya8_z_xu9_two lin3e134_tok lin3e221_blocks lin3e224_class lin3e257_budget lin3e308_gate lin3e308_test lin3e395_band lin3e787_stop lin3f27_link lin3h92_meter lin3h94_tail lin3v04_band lin3v20_room lin3v20_tail4 lin3x03_tape lin3xs6_z_x07_site lin3x07_short lin3xh4_strail lin3e134_tok.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
From L3 Require lin3xh4_pass lin3xu9_site lin3ya8_z_xu9_route lin3ya3_z_xt6_route lin3e709_walk lin3v20_room.
Import lin3h92_meter lin3e27_geo lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop.
From L3 Require Import lin3e697_power lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow lin3ya0_z_w48_pow lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3y01g_cap lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xu9_line.
From L3 Require lin3ya5_num lin3ya5_site lin3ya5_route lin3e308_factor lin3e699_pin lin3xs6_z_x07_four lin3ya7_exit lin3ya3_z_xs4_line lin3ya3_lstop lin3x07_short.
From L3 Require lin3yb2_route lin3xw6_chain lin3v20_room lin3h94_tail lin3h96_series lin3e92_inv lin3xv3_num lin3e134_tok lin3v20_tail4 lin3xs6_z_x07_site lin3x07_short.
(* lin3yb2_line: LATE AND NESTED LATE CROSSTWO ON THE LINE, any depth, below 60/13: lin3yb2_route.late_land at route_even true, the site lin3yb2_route.two_line.
   lateL2 k : the line's token at the index two on.  Exit FV, size qeShort.  LinePass.  No test, no level cap. *)
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Definition lateL2 (k:nat) : Z := tokJ k (lin3e227_relay.nextEight (lin3h05_origin.indexO true (lastTurnL k)+8)+2) (S (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true (lastTurnL k)))))+2).
Section Line.
Variables (n e0:nat) (es:list nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation u1 := (lin3h94_tail.turnsLeftO true (S n) (S kk)).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S kk))))).
Hypothesis K9 : 9<=ka.
Hypothesis Irr : ka mod 4=1.
Hypothesis FD : lin3h05_origin.first_dateO true ka<=QL.
Lemma line_two_meter : lin3e92_inv.expOK (jj+2) (S dd+2) /\ Yq ka (jj+2) (2+S dd)=(1021*measuredL ka QL)%Z.
Proof.
 pose proof (lin3v20_tail4.large_line true n QL FD) as Lg. unfold lin3e224_class.largeExp in Lg.
 split;[unfold lin3e92_inv.expOK;clear -Lg;lia|].
 replace jj with (17+8*(QL+2)) by (unfold lin3e227_relay.nextEight,lin3h05_origin.indexO;cbn [origin];clear;lia).
 replace dd with (2+2*(QL+2)) by (unfold lin3e227_relay.twoExtra,lin3h05_origin.countO;cbn [origin];clear;lia).
 set (j:=17+8*(QL+2)). set (d:=2+2*(QL+2)). assert (K:3<=ka) by (clear - K9;lia).
 assert (U:Yq ka j (2+d)=measuredL ka QL) by exact (meter_formulaL ka (QL+2)).
 assert (E:j=4*d+9 /\ 6<=d) by (unfold j,d;clear;lia). clearbody j d.
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 replace (2+S d) with (S (2+d)) by lia. rewrite (lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ;lia). lia.
Qed.
Hypothesis Test : lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossTwo.
Hypothesis Lo : (60*(1021*measuredL ka QL)<13*2^pK ka)%Z.
Hypothesis Win : lin3xw6_chain.nestW ka e0 es (lateL2 ka).
Theorem line_two_passF : lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.FV (lin3x07_short.qeShort n).
Proof.
 intros FbN Rr c Bs. assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & _).
 destruct line_two_meter as (Ex & Y).
 destruct (lin3yb2_route.two_line true n FbN QL Rr e0 es c K (conj FD (conj Count (conj Room2 Fit))) Test ltac:(rewrite Y;exact Lo) Win Bs) as (mid & w & Run & Gs & At & Ser & A4 & X & N & _).
 pose proof (lin3xs6_z_x07_four.turns_four n Irr K9) as U4.
 assert (Eu:u1=u4+3).
 { destruct (lin3h94_tail.turns_specO true (S n) (S (S (S (S kk)))) ltac:(clear - Room2;lia)) as (_ & L4).
   destruct (lin3h94_tail.turns_specO true (S n) (S kk) ltac:(clear - Room2;lia)) as (_ & L2).
   rewrite Lc in L2,L4. clear - L2 L4 U4. lia. }
 pose proof (lin3h96_series.count_smallO true n) as Cs. destruct (lin3h94_tail.turns_specO true (S n) (S kk) ltac:(clear - Room2;lia)) as (_ & L1).
 pose proof (lin3yb2_route.late_land true n (lin3ya3_z_xt6_route.route_even true n Ev Lc) FbN (S kk) (lin3h94_tail.trailIndexO ka true (S kk)) (S dd) (jj+2) (S dd+2) e0 es w Rr K A4 X N ltac:(clear;lia) Ex Win Ser
   ltac:(split;[rewrite Eu;clear -U4;lia|clear -L1 Cs;lia]) ltac:(clear -L1 Cs Room2 X;unfold lin3h05_origin.pairsO,lin3e227_relay.twoExtra,lin3h05_origin.countO in *;cbn [origin] in *;lia) Gs) as T.
 destruct (T mid At) as (dst & Run2 & Md).
 assert (W:lin3yb2_route.lateW (lin3ya3_z_xt6_route.route_even true n Ev Lc) u1 (S dd)=lin3x07_short.qeShort n+1).
 { assert (E2:lin3h94_tail.turnsLeftO true (S n) (S (S kk))=u4+2).
   { destruct (lin3h94_tail.turns_specO true (S n) (S (S (S (S kk)))) ltac:(clear - Room2;lia)) as (_ & L4).
     destruct (lin3h94_tail.turns_specO true (S n) (S (S kk)) ltac:(clear - Room2;lia)) as (_ & L2).
     rewrite Lc in L2,L4. clear - L2 L4 U4. lia. }
   unfold lin3yb2_route.lateW,lin3ya3_z_xt6_route.route_even,lin3x07_short.qeShort. cbn [lin3ya3_z_xt6_route.rt_w lin3ya3_z_xt6_route.rt_f lin3ya3_z_xt6_route.rt_x]. unfold lin3h94_tail.tailSeedO.
   rewrite Ev,Lc,E2,Eu. rewrite !Nat.mul_add_distr_r. generalize (u4*(PK ka+3)). generalize dd. clear. intros. lia. }
 unfold lin3yb2_route.lateP in Md. rewrite W in Md.
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.FV) with 1. exact Md.
Qed.
Theorem line_two : lin3ya3_z_xs4_line.LinePass n.
Proof. do 2 eexists. split;[exact line_two_passF|]. split;[apply le_n|apply Nat.le_add_r]. Qed.
End Line.
