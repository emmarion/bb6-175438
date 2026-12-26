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
From L3 Require lin3yb2_line lin3yb3_site lin3yb3_route lin3ya9_lpass lin3xv3_route lin3xv3_cross lin3xt6_route lin3xs6_rel lin3x03_tape lin3xs6_z_x03_tape lin3i03_meter lin3e37_lean lin3ya8_z_xu9_line.
(* lin3yb3_line: THE UPPER BAND 75/16 < R <= 5 ON THE LINE, both stops: LinePass.
   line_two_highF  : CrossTwo, front F1, size lin3xh4_pass.qeShort2 (as lin3ya8_z_xu9_line.pass_dropF);  line_four_highF : CrossFour, front FV (as lin3ya9_lpass.line_four_dropF, its proof with lin3yb3_site.four_dropsH).
   No test, no level cap, no number width. *)
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Import lin3h05_origin.
Definition highL (k:nat) (w:Z) : Prop := (75*w<16*2^pK k /\ 2^pK k<=5*w)%Z.
Section Line.
Variable n:nat.
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (countO true QL)))).
Hypothesis K9 : 9<=ka.
Hypothesis Irr : ka mod 4=1.
Hypothesis FD : first_dateO true ka<=QL.
Section Two.
Local Notation hh := (S (S kk)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Hypothesis Test : lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossTwo.
Hypothesis Band2 : highL ka (1021*measuredL ka QL).
Theorem line_two_highF : lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.F1 (lin3xh4_pass.qeShort2 n).
Proof.
 intros FbN Rr c Bs. assert (K:7<=ka) by (clear - K9;lia). destruct Band2 as (B1 & _).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 destruct (lin3yb2_line.line_two_meter n K9 Irr FD) as (_ & Y).
 destruct (lin3yb3_site.two_lineH true n FbN QL Rr c K (conj FD (conj Count (conj Room2 Fit))) Test ltac:(rewrite Y;exact B1) Bs)
   as (vs & g & p & rest & Rt & mid & Run & Rear & A4 & X & N0 & _ & Ex & P5 & Cap & At).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 pose proof (lin3yb3_route.drops_landR true n (lin3ya3_z_xt6_route.route_even true n Ev Lc) FbN hh _ (S dd) vs g p rest Rt Rr eq_refl K ltac:(unfold lin3e227_relay.twoExtra;clear;lia) U2 (conj A4 (conj X (conj N0 (conj Ex (conj P5 Cap))))) Rear) as T.
 destruct (T mid At) as (dst & Run2 & Md).
 unfold lin3ya8_z_xu9_route.dropsP in Md. rewrite lin3ya8_z_xu9_line.drop_sizeL in Md.
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.F1) with 0. rewrite Nat.add_0_r. exact Md.
Qed.
Theorem line_two_highP : lin3ya3_z_xs4_line.LinePass n.
Proof. do 2 eexists. split;[exact line_two_highF|exact (lin3xh4_pass.size_short2 n)]. Qed.
End Two.
Section Four.
Local Notation hh := (S (S (S (S kk)))).
Local Notation tt := (S (S dd)).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) hh).
Hypothesis Test : lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossFour.
Hypothesis Band4 : highL ka (266864896*measuredL ka QL).
Theorem line_four_highF : lin3xs6_z_x07_site.passF n (wid n) lin3f27_link.FV (lin3x07_short.qeShort n+(if lin3e709_walk.lastSide false u4 then 0 else 1)).
Proof.
 intros FbN Rr c Bs. assert (K:7<=ka) by (clear - K9;lia). destruct Band4 as (B1 & B2). cbv zeta in B1,B2. rewrite <-(lin3ya9_lpass.line_six n K9 Irr FD) in B1,B2.
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & _ & Room2 & _).
 destruct (lin3yb3_site.four_dropsH true n FbN QL Rr c K (lin3ya9_lpass.line_prepared n K9 Irr FD) Test B1 B2 Bs)
  as (vs & g & p & rest & Rt & cr & mid & Run & Rear & RP & RN & A4 & X & N & Ei & Ex & Cap & At).
 rewrite <-Ei in B2.
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct (lin3xv3_cross.cross_series true n hh tt (lin3e37_lean.L6K ka) A4 X N ltac:(unfold lin3e227_relay.twoExtra;clear;lia) Ex ltac:(clear - B2 Pos;lia) Cap (N.le_refl _)) as (Ser & _ & _).
 cbv zeta in Ser.
 pose proof (lin3h96_series.count_smallO true n) as Cs. pose proof (lin3xs6_z_x07_four.turns_four n Irr K9) as U4.
 assert (Sm:2*tt+2*u4<=cntA (S n) true+2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N) as (_ & L). clear - L X A4 Room2. unfold lin3h94_tail.trailIndexO,lin3e368_origin.pairBase,lin3e227_relay.twoExtra,pairsO,countO,lin3e368_origin.firstIndex in *. cbn [lin3e368_origin.origin] in *. lia. }
 pose proof (lin3xv3_route.older_route true n (lin3xt6_route.route_even true n Ev Lc) FbN hh _ tt (lin3e37_lean.L6K ka) vs g p rest cr Rt Rr eq_refl A4 X N) as T.
 cbv zeta in T. specialize (T Ser ltac:(clear - Sm Cs U4;lia) ltac:(clear - Sm Cs U4;lia) (lin3xu9_two.lean_broad ka K) Rear RP RN).
 destruct (T mid At) as (dst & Run2 & Md).
 exists dst,3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 unfold lin3xs6_z_x03_tape.enteredF. refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ Md). intros e He.
 unfold lin3xv3_route.olderP in He. rewrite (lin3ya9_lpass.drop_size n K9 Irr Ev Lc) in He. apply (proj2 (lin3xs6_rel.marginF_low 9 _ _ _ _ _ e ltac:(lia))).
 replace (lin3x07_short.qeShort n+(if lin3e709_walk.lastSide false u4 then 0 else 1)+lin3x03_tape.slack lin3f27_link.FV) with (S (lin3x07_short.qeShort n)+(if lin3e709_walk.lastSide false u4 then 0 else 1)) by (cbn [lin3x03_tape.slack];clear;lia).
 exact He.
Qed.
Theorem line_four_highP : lin3ya3_z_xs4_line.LinePass n.
Proof.
 do 2 eexists. split;[exact line_four_highF|]. destruct (lin3e709_walk.lastSide false u4);clear;lia.
Qed.
End Four.
End Line.
