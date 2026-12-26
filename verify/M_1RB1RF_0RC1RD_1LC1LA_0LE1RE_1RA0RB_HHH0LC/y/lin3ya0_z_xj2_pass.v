(* lin3ya0_z_xj2_pass: lin3xj2_pass, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e707_token lin3w08_flag lin3e308_factor lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3v21_fser lin3xj2_room lin3xj2_trail lin3xs6_z_xj2_trail lin3xj2_ser lin3xj2_tail lin3e257_budget lin3e368_origin lin3e395_band lin3f12_gap lin3xs6_z_f12_gap lin3f14_gap lin3f27_link lin3xs6_z_f27_link lin3h92_meter lin3h94_tail lin3v20_lfour lin3v20_price lin3v20_room lin3v20_series4 lin3v20_tail4 lin3v20_trail4 lin3xs6_z_v20_trail4 lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_site lin3x03_tape lin3xs6_z_x03_tape lin3x07_site lin3xs6_z_x07_site.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e37_lean.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin.
Import ListNotations.
From L3 Require Import lin3r_rules lin3e35_kap.
From L3 Require Import lin3e27_geo lin3e36_res lin3e83_law lin3e308_gate lin3e308_test lin3e368_origin lin3e787_stop lin3h92_meter.
From L3 Require Import lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3y01g_cap.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xj2_pass.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Cross.
Variable n:nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S (S kk))).
Local Notation tt := (S (S dd)).
Local Notation aa := (lin3h94_tail.trailIndexO ka true hh).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S kk)).
Theorem pass_four_lean : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossFour -> lin3xj2_room.leanRoomL n ->
 lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.F1 (lin3v20_lfour.qeFour n).
Proof.
 intros Irr K9 FD Test Lr FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 unfold lin3xj2_room.leanRoomL in Lr. change (lin3v20_lfour.fourT n) with tt in Lr. change (lin3v20_lfour.fourI n) with (lin3e36_res.i0K ka+(aa-2)) in Lr.
 pose proof (lin3xj2_ser.room_exact ka _ _ K Lr) as Ex. pose proof Ex as Guard. rewrite <-lin3f12_gap.six_gap in Guard.
 destruct (lin3xj2_tail.tail_leanO true n FbN QL Rr c FD Count Room2 Fit Test Guard Bs)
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
 destruct (lin3xj2_ser.series_leanO true n QL (L6K ka) FD Room2 Test Ex (N.le_refl _)) as (Ser & _ & Sm & _).
 assert (Out:exists dst,mid2 -[tm]->+ dst /\
  lin3xs6_z_i44_pass.enteredM (lin3e395_band.initial_width (S n) FbN) (S n) true (4*PK ka+12+lin3h94_tail.turnsLeftO true (S n) hh*(PK ka+3)+tt) 3 Rr dst).
 { destruct Ser as [Ser|(Ser & T14)].
   - exact (lin3xs6_z_v20_trail4.four_exitO true n FbN hh aa tt _ _ Rr mid2 Ev Lc ltac:(clear - K;lia) Xa
      ltac:(clear - Room2;lia) Ser ltac:(clear;lia) Sm U4 G12 G3 RP Rs Tl).
   - exact (lin3xs6_z_xj2_trail.exit_leanO true n FbN hh aa tt _ _ Rr mid2 Ev Lc ltac:(clear - K;lia) Xa
      ltac:(clear - Room2;lia) Lr T14 Ser ltac:(clear;lia) Sm U4 G12 G3 RP Rs Tl). }
 destruct Out as (dst & Run3 & En).
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run2 Run3)|].
 split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.F1) with 0. rewrite Nat.add_0_r.
 exact (lin3xs6_z_x03_tape.entered_inst _ _ true _ _ _ _ En).
Qed.
End Cross.
Local Open Scope Z_scope.
Local Opaque pK lin3e35_kap.P0K Yq Z.pow lin3h92_meter.lastTurnL.
Local Open Scope bool_scope.
Definition fourLeanT (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q (5*256*1021+1) 1 &&& overT k Q (60*256*1021*1021) 13.
Section Num.
Variables (n:nat) (Q:Z).
Hypothesis K : (9<=level n)%nat.
Hypothesis T : turnT (level n) Q=true.
Theorem pass_lean : (level n mod 4=1)%nat -> fourLeanT (level n) Q=true ->
 lin3xs6_z_x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) lin3f27_link.F1 (lin3v20_lfour.qeFour n).
Proof.
 intros K41 H. assert (K7:(7<=level n)%nat) by (clear - K;lia). unfold fourLeanT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (band_base n Q T) as (E & Y & P).
 apply (under_ok _ _ Q E Y (5*256*1021+1) 1 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (60*256*1021*1021) 13 ltac:(discriminate) ltac:(discriminate)) in B.
 pose proof (first_ok n Q K7 T F) as Fd.
 assert (A':5*256*1021*measuredL (level n) (lastTurnL (level n))<2^pK (level n)) by (revert A P;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia).
 assert (B':2^pK (level n)<=5*1021*256*1021*measuredL (level n) (lastTurnL (level n))) by (revert B P;generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n));clear;intros;lia).
 exact (pass_four_lean n K41 K Fd (four_spec n K7 Fd P A' B') (lin3xj2_room.lean_roomL n K7 Fd P A' B)).
Qed.
End Num.
End WidthS.
