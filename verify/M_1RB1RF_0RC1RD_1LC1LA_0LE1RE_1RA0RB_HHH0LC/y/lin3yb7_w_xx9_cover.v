(* lin3yb7_w_xx9_cover (stage lin3xx9, by hand): ROOT_extra LEAVES THE LINE COVER, over the current line base lin3yb7_w_xy1_line4.
   extra_ends       : at a line level in ROOT_extra each of the four stop endings gives stepFrom, or the row gap ownGap4 k (the rows are asked for with the root row's growth from C)
   extra_level      : ROOT_extra k gives stepAt k, or lineGap3 k, or rowsGapL4 k
   extra_off        : ANY line statement with ROOT_extra k as one alternative loses it, at that price
   rootGap2X        : lin3yb1_line2.rootGap2 without ROOT_extra
   line_level_extra : line_level4 with rootGap2X in place of rootGap2.
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e573_order lin3e584_row lin3h17_e546_gate lin3h05_origin lin3h92_meter lin3h15_e504_hist lin3e257_measured lin3e259_index lin3e227_upper lin3f27_link lin3f27_fold lin3h68_root lin3x03_mid lin3x03_tape lin3x32_frame lin3xw5_facts lin3xw5_cover lin3xw5_use lin3xx2_exit lin3xx2_rest lin3xx2_cover lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3ya9_lcover lin3ya1_rung lin3ya1_cond lin3ex1_levels lin3yb1_own lin3yb1_root lin3yb1_cover lin3yb1_line lin3yb1_line2 lin3xx9_sweep lin3xx9_root lin3xs6_z_x07_four lin3yb1_low lin3yb1_step2 lin3yb1_grow2 lin3h78_wide lin3e38_lvl lin3w09_rect lin3yb1_kind2 lin3yb7_w_yb1_line3 lin3yb1_grow3 lin3yb1_date lin3yb7_w_xy1_ckind lin3yb7_w_xy1_line4.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation ownGap4 := lin3yb7_w_xy1_line4.ownGap4.
Local Notation lineGap3 := lin3yb7_w_yb1_line3.lineGap3.
Local Notation rowsGapL4 := lin3yb7_w_xy1_line4.rowsGapL4.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation meas k := (266864896*lin3h92_meter.measuredL k (lastTurnL k))%Z.
Local Opaque lin3h68_root.rootDateL lastTurnL lin3h92_meter.measuredL lin3e83_law.pK.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation ROOT_extra := lin3yb1_root.ROOT_extra.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation winOK := lin3ya7_step.winOK.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Section Line.
Variable N : nat.
Local Notation k := (level N).
Local Notation C := (rootC (level N)).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Hypothesis Rx : ROOT_extra k.
Lemma extra_facts : lin3xx9_root.extraAt N C.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). destruct Rx as (O & Np & T). pose proof (lin3yb1_own.own_early N _ Kz K9) as Er.
 split;[exact (lin3yb1_own.own_over k ltac:(lia))|]. split;[exact O|]. split;[exact Np|]. split;[exact T|lia].
Qed.
(* any ending: the exit, and its sizes at both dates C and S C *)
Theorem extra_exit z QE fr qe : N=S (S (S (S z))) -> 1<=z -> k=S z+7 -> Q<=QE<=S Q -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z ->
 (forall CR ws,C<=CR<=S C -> rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE)<=8*topT N (S z) -> winOK N (S z) CR (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE))) ->
 stepFrom N \/ ownGap4 k.
Proof.
 intros EN Z1 Kz Hq Ex Nf Zero Win. assert (K7:7<=k) by lia. pose proof extra_facts as Fx. pose proof (proj1 (proj2 Fx)) as O.
 pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_date N _ Kz K9) as (Ed & T3). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 pose proof (lin3yb1_own.own_depth N _ Kz K9) as HD. pose proof (lin3yb1_own.own_open N K9) as Lf.
 assert (T13:lin3yb1_own.rootT k=1 \/ lin3yb1_own.rootT k=3).
 { pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite O in D. clear - D Ec T3. lia. }
 assert (Lim:forall q,q<=4*rootM k+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz);lia).
 assert (Room:forall q,q<=4*rootM k+11 -> lin3h05_origin.roomAtO true N q) by (intros q H;apply (lin3yb1_own.own_room N _ Kz K9 K41);lia).
 assert (RoomC:forall q,q<C -> lin3h05_origin.roomAtO true N q) by (intros q H;apply (lin3yb1_own.own_room N _ Kz K9 K41);lia).
 destruct (lin3yb7_w_xy1_line4.own4_dec k) as [G|NG];[right;exact G|]. destruct (lin3yb7_w_xy1_line4.own_off k K9 NG) as (Tp & NT & Ro & c0 & CM & Sz & Ti). clear NG.
 assert (R:lin3ya7_rest.rowsGiven N (rootM k) C QE).
 { exact (lin3yb7_w_xy1_ckind.rows_offC N (rootM k) c0 (conj K9 (le_n _)) Lf Lim Tp NT CM Sz Ti Ro Room C QE ltac:(lia) (lin3yb1_grow3.grow_ownC N _ C QE Kz K9 Tp ltac:(lia) Hq)). }
 clear Tp NT Ro c0 CM Sz Ti. left.
 pose proof (lin3xx9_root.law_extra N (rootM k) (lin3yb1_own.rootT k) T13 K7 HD) as LX. cbv zeta in LX. rewrite <-Ed in LX. destruct (LX Fx Bg RoomC) as (f & RL). clear LX.
 destruct R as (lc & lt & qs & hc & P & g & ws & all & Orb & Sh & Len & Gr & Lk).
 pose proof (lin3xx9_root.grow_one N C (S QE) O ltac:(lia)) as G1.
 assert (Gr':rowsGrow all+rowGrow (d0 N) (r0 N) C (S QE)<=8*topT N (S z)) by (revert Gr;replace (N-2) with (S (S z)) by (clear - EN;lia);exact (fun H=>H)).
 assert (Gs:rowsGrow all+rowGrow (d0 N) (r0 N) (S C) (S QE)<=8*topT N (S z)) by (refine (Nat.le_trans _ _ _ _ Gr');rewrite <-G1;clear;lia).
 pose proof (Win C all ltac:(lia) Gr') as (W1 & _ & W3 & W4). pose proof (Win (S C) all ltac:(lia) Gs) as (_ & W2 & _).
 assert (W:winOK N (S z) (S C) (S QE) qe (rowsGrow all+(rowGrow (d0 N) (r0 N) (S C) (S QE)+(upperP k+2)))) by (rewrite G1;exact (conj W1 (conj W2 (conj W3 W4)))).
 clear W1 W2 W3 W4 Win G1 Gr Gr' Gs T13 Ed Ec. revert K9 K41 Lf Bg Er Hq Zero RL Ex Orb Len W Lk. generalize (lin3xx9_root.Brx N C (lin3x03_mid.cutRow N (rootM k) (lin3yb1_own.rootT k))) as Br. clear Rx Fx Lim Room RoomC Kz HD. intros.
 intros src dst0 Start Run En. rewrite EN in *.
 change (lin3x32_frame.lineEntry (S (S (S z))) (z-0) dst0) in En. rewrite Nat.sub_0_r in En.
 refine (lin3xx9_sweep.restG _ z _ _ _ Br f QE fr qe src dst0 Z1 K9 K41 Lf _ _ Zero RL Ex Nf _ Start Run En);[clear - Bg;lia|clear - Er Hq;lia|].
 do 8 eexists. split;[exact Orb|]. split;[exact Sh|]. split;[exact Len|]. split;[exact W|]. intros lo hi. exact (Lk f lo hi).
Qed.
Theorem extra_ends : (lin3ya3_z_xs4_line.LinePass N \/ lateStop N \/ goneStop N \/ leanStop N) -> stepFrom N \/ ownGap4 k.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 assert (Gone:forall CR ws,C<=CR<=S C -> rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S Q)<=8*topT N (S z) -> winOK N (S z) CR (S Q) (lin3xs6_z_x07_four.qeLift N+upperP k+3) (rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S Q))).
 { intros CR ws H G. exact (lin3ya7_rest.win_gone N (S z) CR _ Kz ltac:(lia) (lin3yb1_own.own_lift N _ Kz K9 K41 _ H) (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))). }
 intros [(fr0 & qe & Pa & Near)|[(LP & V)|[(LP & Toll & Fee)|LS]]].
 - refine (extra_exit z Q (lin3x03_tape.settle fr0) qe EN Z1 Kz ltac:(lia) (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) Zq _).
   intros CR ws H G. exact (lin3ya7_step.win_pass N (S z) CR qe ws Kz (lin3yb1_own.own_full N _ Kz K9 K41 _ H) Near G).
 - refine (extra_exit z (S Q) _ _ EN Z1 Kz ltac:(lia) (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) V _).
   intros CR ws H G. exact (lin3ya7_step.win_late N (S z) CR ws Kz (lin3yb1_own.own_lift N _ Kz K9 K41 _ H) G).
 - exact (extra_exit z Q _ _ EN Z1 Kz ltac:(lia) (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) Zq Gone).
 - exact (extra_exit z Q _ _ EN Z1 Kz ltac:(lia) (proj1 (lin3xx2_rest.lean_exit N K9 LS)) ltac:(discriminate) Zq Gone).
Qed.
End Line.
Theorem extra_level k : 9<=k -> k mod 4=1 -> ROOT_extra k -> lin3ex1_levels.stepAt k \/ lineGap3 k \/ rowsGapL4 k.
Proof.
 intros K9 K41 Rx. pose proof (lin3yb1_line.level_four k K9) as E.
 assert (En:(lin3ya3_z_xs4_line.LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4)) -> stepFrom (k-4) \/ rowsGapL4 k).
 { intro H. pose proof (extra_ends (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) ltac:(rewrite E;exact Rx) H) as [S|G];[left;exact S|right]. rewrite E in G. exact (conj H G). }
 assert (LR:lin3xw5_use.lineRests rowsGapL4 k) by (unfold lin3xw5_use.lineRests;cbv zeta;split;[|split];intro H;apply En;tauto).
 destruct (lin3ya1_rung.line_off_gaps6 rowsGapL4 k K9 K41 LR) as [S|[G|G]];[left;exact S| |right;right;exact G].
 unfold lin3ya1_rung.lineGap6 in G. unfold lin3yb7_w_yb1_line3.lineGap3. destruct G as [G|[G|[G|G]]];[tauto|tauto|tauto|].
 pose proof (lin3xx2_cover.lean_kind (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) ltac:(rewrite E;exact G)) as LS.
 destruct (En ltac:(tauto)) as [S|H];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|tauto].
Qed.
Theorem extra_off k (X:Prop) : 9<=k -> k mod 4=1 -> X \/ ROOT_extra k -> X \/ lin3ex1_levels.stepAt k \/ lineGap3 k \/ rowsGapL4 k.
Proof. intros K9 K41 [H|H];[left;exact H|right;exact (extra_level k K9 K41 H)]. Qed.
Definition rootGap2X (k:nat) : Prop := lin3yb1_root.ROOT_miss_odd k \/ lin3yb1_root.ROOT_miss_even k \/ lin3yb1_root.ROOT_occ_one k \/ lin3yb1_line2.ROOT_three_high k \/ lin3yb1_line2.ROOT_three_tall k.
Theorem gap2x_split k : lin3yb1_line2.rootGap2 k <-> ROOT_extra k \/ rootGap2X k.
Proof. unfold lin3yb1_line2.rootGap2,rootGap2X. tauto. Qed.
Theorem line_level_extra k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ lineGap3 k \/ rootGap2X k \/ rowsGapL4 k.
Proof.
 intros K9 K41. pose proof (lin3yb7_w_xy1_line4.line_level4 k K9 K41) as L. pose proof (extra_level k K9 K41) as X. pose proof (proj1 (gap2x_split k)) as G. tauto.
Qed.
