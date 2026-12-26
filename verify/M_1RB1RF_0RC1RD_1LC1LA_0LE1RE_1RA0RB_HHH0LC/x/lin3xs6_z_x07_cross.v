(* lin3xs6_z_x07_cross: lin3x07_cross WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x07_cross. *)
From L3 Require lin3e257_budget lin3e368_origin lin3e395_band lin3f12_gap lin3xs6_z_f12_gap lin3f14_gap lin3f27_link lin3xs6_z_f27_link lin3h92_meter lin3h94_tail lin3v20_lfour lin3v20_price lin3v20_room lin3v20_series4 lin3v20_tail4 lin3v20_trail4 lin3xs6_z_v20_trail4 lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_site lin3x03_tape lin3xs6_z_x03_tape lin3x07_site lin3xs6_z_x07_site.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e37_lean.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin.
Import ListNotations.
From L3 Require Import lin3x07_cross.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Cross.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S (S kk))).
Local Notation tt := (S (S dd)).
Local Notation aa := (lin3h94_tail.trailIndexO ka true hh).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S kk)).
Lemma date_gate : 7<=ka -> lin3x07_site.rootDatesV n CR -> lin3h05_origin.first_dateO true ka<=QL.
Proof.
 intros K (Lim & Over & _ & Late).
 exact (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (lin3x03_site.date_early n CR K Lim Over) Late)).
Qed.
Theorem pass_twoF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3x03_ltwo.twoBand n ->
 lin3xs6_z_x07_site.passF n (wid n) (lin3x03_ltwo.frTwo u2) (lin3x03_ltwo.qeTwo n).
Proof.
 intros Irr K FD (En & Bad & Band) FbN Rr c Bs.
 destruct (lin3v20_room.stop_room n Irr K) as (Ev & Lc & Count & _ & Fit & _ & _ & U4).
 destruct (lin3xs6_z_x03_ltwo.exitF_two true n FbN QL Rr c Ev Lc FD Count Fit En Bad (lin3x03_ltwo.band_full n Band) U4 Bs) as (dst & Run & Pd).
 exists dst. exists 3. split;[exact Run|]. split;[left;reflexivity|exact Pd].
Qed.
Theorem pass_fourF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3v20_lfour.fourBand n ->
 lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.F1 (lin3v20_lfour.qeFour n).
Proof.
 intros Irr K9 FD (Test & Ar) FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 change (lin3v20_lfour.fourT n) with tt in Ar. change (lin3v20_lfour.fourI n) with (lin3e36_res.i0K ka+(aa-2)) in Ar.
 pose proof (lin3v20_series4.head_fourO true n QL FD Room2 Ar) as Guard.
 destruct (lin3v20_tail4.tail_fourO true n FbN QL Rr c FD Count Room2 Fit Test Guard Bs)
   as (s & x & mid2 & Run2 & CD & Tl).
 cbv zeta in Tl. destruct Tl as (_ & Tl).
 pose proof Bs as (Gt & _).
 destruct (lin3v20_price.rear_priceG ka _ _ jj dd s x ltac:(clear - K;lia) Gt CD
   (lin3v20_price.spec_gates ka jj dd ltac:(clear - K;lia) (lin3v20_tail4.large_line true n QL FD) Test)) as (RP & Rs).
 cbv zeta in RP,Rs.
 rewrite lin3f12_gap.six_gap in Tl.
 pose proof Test as (_ & Pay2 & Three & _).
 destruct (lin3f14_gap.cycle_band ka jj dd ltac:(clear - K;lia) Pay2 Three) as (G12 & G3).
 assert (Xa:lin3e368_origin.firstIndex true hh=lin3e36_res.i0K ka+aa).
 { pose proof FD as L'. apply lin3h05_origin.correct_dateO in L'.
   unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3h05_origin.pairsO,lin3e36_res.i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2) as H0. clear - L' H0 K. change (lin3e368_origin.origin true) with 1 in *. lia. }
 destruct (lin3v20_series4.series_fourO true n QL (L6K ka) FD Room2 Test Ar (N.le_refl _)) as (Ser & _ & Sm & _).
 destruct (lin3xs6_z_v20_trail4.four_exitO true n FbN hh aa tt _ _ Rr mid2 Ev Lc ltac:(clear - K;lia) Xa
   ltac:(clear - Room2;lia) Ser ltac:(clear;lia) Sm U4 G12 G3 RP Rs Tl) as (dst & Run3 & En).
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run2 Run3)|].
 split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.F1) with 0. rewrite Nat.add_0_r.
 exact (lin3xs6_z_x03_tape.entered_inst _ _ true _ _ _ _ En).
Qed.
Theorem line_stop_fourV : ka mod 4=1 -> 9<=ka -> lin3x07_site.rootDatesV n CR -> lin3v20_lfour.fourBand n ->
 lin3xs6_z_x07_site.lineStopV n CR rootRow (wid n) (S QL) lin3f27_link.F1 (lin3v20_lfour.qeFour n).
Proof.
 intros Irr K RD B. assert (K7:7<=ka) by (clear - K;lia).
 exact (lin3xs6_z_x07_site.stop_passV n CR rootRow _ lin3f27_link.F1 _ K7 RD (pass_fourF Irr K (date_gate K7 RD) B)).
Qed.
End Cross.
