(* lin3yb7_w_yb1_line7 (stage lin3yb1), written by work/lin3yb1/gen_line7.py: THE LINE LEVEL WITH ONE ROOT GAP, ROOT_three_high.  k = level N = 1 mod 4, k >= 9.
   extra_ends7 : lin3yb7_w_xx9_cover.extra_ends with ownGap5 in place of ownGap4 (copied; only the rows cover differs), so GAP_carry_tall does not come back.
   line_rests7, line_level7 : lin3yb7_w_yb1_line6.line_rests6, line_level6 without ROOT_extra.   gap7_in : the list lies in the list of line_level6.
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e584_row lin3e227_upper lin3e573_order lin3e570_row lin3e659_bound lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3h68_root lin3f27_link lin3f27_fold lin3x03_mid lin3x10_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xw5_facts lin3xw5_cover lin3xw5_use lin3xx2_rest lin3xx2_cover lin3ya1_rung lin3ya1_cond lin3ex1_levels lin3yb1_own lin3yb1_root lin3yb1_line lin3yb1_line2 lin3yb7_w_yb1_line3 lin3yb7_w_xy1_line4 lin3yb7_w_yb1_grow5 lin3yb1_mlaw lin3yb1_mroot lin3xx9_root lin3xx9_sweep lin3yb7_w_xx9_cover lin3yb7_w_yb1_line6 lin3xy3_cover lin3yb7_w_yb1_ckind6 lin3yb7_w_yb1_line5 lin3yb1_cover lin3yb1_kind lin3yb1_kind2 lin3yb1_rows2 lin3yb7_w_yb1_ckind lin3yb1_date lin3yb1_step2 lin3yb1_low lin3yb1_grow3 lin3ex6u_y01h_orbit lin3h05_origin lin3h17_e546_gate lin3h78_wide.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e35_kap lin3e20_zone lin3e41_tow lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation rootGap2 := lin3yb1_line2.rootGap2.
Local Notation lineGap3 := lin3yb7_w_yb1_line3.lineGap3.
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation lateStop := lin3xw5_cover.lateStop.
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Notation leanStop := lin3xx2_rest.leanStop.
Local Opaque lin3h68_root.rootDateL lastTurnL.
From L3 Require Import lin3yb1_cover.
Local Notation low3 := lin3yb1_line2.low3.
Local Notation rowsGiven := lin3ya7_rest.rowsGiven.
Local Notation rowsBumpedG := lin3yb1_rows2.rowsBumpedG.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation GAP_carry_top := lin3yb7_w_yb1_line3.GAP_carry_top.
Local Notation GAP_carry_mid := lin3yb7_w_yb1_line3.GAP_carry_mid.
Local Notation GAP_carry_tied := lin3yb7_w_yb1_line3.GAP_carry_tied.
Local Notation ownGap5 := lin3yb7_w_yb1_line6.ownGap5.
Local Notation rowsGapL5 := lin3yb7_w_yb1_line6.rowsGapL5.
Local Notation winOK := lin3ya7_step.winOK.
Local Notation ROOT_extra := lin3yb1_root.ROOT_extra.
Local Notation ROOT_three_high := lin3yb1_line2.ROOT_three_high.
(* the root over its toll at an odd date *)
Section Extra.
Variable N : nat.
Local Notation k := (level N).
Local Notation C := (rootC (level N)).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Hypothesis Rx : ROOT_extra k.
(* any ending: the exit, and its sizes at both dates C and S C *)
Theorem extra_exit7 z QE fr qe : N=S (S (S (S z))) -> 1<=z -> k=S z+7 -> Q<=QE<=S Q -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z ->
 (forall CR ws,C<=CR<=S C -> rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE)<=8*topT N (S z) -> winOK N (S z) CR (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S QE))) ->
 stepFrom N \/ ownGap5 k.
Proof.
 intros EN Z1 Kz Hq Ex Nf Zero Win. assert (K7:7<=k) by lia. pose proof (lin3yb7_w_xx9_cover.extra_facts N K9 K41 Rx) as Fx. pose proof (proj1 (proj2 Fx)) as O.
 pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_date N _ Kz K9) as (Ed & T3). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 pose proof (lin3yb1_own.own_depth N _ Kz K9) as HD. pose proof (lin3yb1_own.own_open N K9) as Lf.
 assert (T13:lin3yb1_own.rootT k=1 \/ lin3yb1_own.rootT k=3).
 { pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite O in D. clear - D Ec T3. lia. }
 assert (Lim:forall q,q<=4*rootM k+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz);lia).
 assert (Room:forall q,q<=4*rootM k+11 -> lin3h05_origin.roomAtO true N q) by (intros q H;apply (lin3yb1_own.own_room N _ Kz K9 K41);lia).
 assert (RoomC:forall q,q<C -> lin3h05_origin.roomAtO true N q) by (intros q H;apply (lin3yb1_own.own_room N _ Kz K9 K41);lia).
 destruct (lin3yb7_w_yb1_line6.own5_dec k) as [G|NG];[right;exact G|]. destruct (lin3yb7_w_yb1_line6.own_off5 k K9 NG) as (Tp & NT & Ro & c0 & CM & Sz & Ti). clear NG.
 assert (R:lin3ya7_rest.rowsGiven N (rootM k) C QE).
 { exact (lin3yb7_w_yb1_ckind6.rows_offC N (rootM k) c0 (conj K9 (le_n _)) Lf Lim Tp NT CM Sz Ti Ro Room C QE ltac:(lia) (lin3yb1_grow3.grow_ownC N _ C QE Kz K9 Tp ltac:(lia) Hq)). }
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
Theorem extra_ends7 : (lin3ya3_z_xs4_line.LinePass N \/ lateStop N \/ goneStop N \/ leanStop N) -> stepFrom N \/ ownGap5 k.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 assert (Gone:forall CR ws,C<=CR<=S C -> rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S Q)<=8*topT N (S z) -> winOK N (S z) CR (S Q) (lin3xs6_z_x07_four.qeLift N+upperP k+3) (rowsGrow ws+rowGrow (d0 N) (r0 N) CR (S Q))).
 { intros CR ws H G. exact (lin3ya7_rest.win_gone N (S z) CR _ Kz ltac:(lia) (lin3yb1_own.own_lift N _ Kz K9 K41 _ H) (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))). }
 intros [(fr0 & qe & Pa & Near)|[(LP & V)|[(LP & Toll & Fee)|LS]]].
 - refine (extra_exit7 z Q (lin3x03_tape.settle fr0) qe EN Z1 Kz ltac:(lia) (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) Zq _).
   intros CR ws H G. exact (lin3ya7_step.win_pass N (S z) CR qe ws Kz (lin3yb1_own.own_full N _ Kz K9 K41 _ H) Near G).
 - refine (extra_exit7 z (S Q) _ _ EN Z1 Kz ltac:(lia) (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) V _).
   intros CR ws H G. exact (lin3ya7_step.win_late N (S z) CR ws Kz (lin3yb1_own.own_lift N _ Kz K9 K41 _ H) G).
 - exact (extra_exit7 z Q _ _ EN Z1 Kz ltac:(lia) (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) Zq Gone).
 - exact (extra_exit7 z Q _ _ EN Z1 Kz ltac:(lia) (proj1 (lin3xx2_rest.lean_exit N K9 LS)) ltac:(discriminate) Zq Gone).
Qed.
End Extra.
Lemma extra_dec k : {ROOT_extra k}+{~ROOT_extra k}.
Proof. unfold lin3yb1_root.ROOT_extra. apply dec_and;[apply Nat.eq_dec|apply dec_and;[destruct (lin3yb1_root.pays_dec k) as [P|P];[right;tauto|left;exact P]|apply Z_le_dec]]. Qed.
Theorem four_ends7 N : 9<=level N -> level N mod 4=1 -> LinePass N \/ lateStop N \/ goneStop N \/ leanStop N -> stepFrom N \/ ROOT_three_high (level N) \/ ownGap5 (level N).
Proof.
 intros K9 K41 H. destruct (extra_dec (level N)) as [Rx|Nx].
 - destruct (extra_ends7 N K9 K41 Rx H) as [S|G];[left;exact S|right;right;exact G].
 - destruct (lin3yb7_w_yb1_line6.four_ends6 (fun _=>False) lin3yb7_w_yb1_line6.rootGap6 (fun j _ _ G=>or_intror G) lin3yb7_w_yb1_line6.none_step N K9 K41 H) as [S|[[G|G]|G]];[left;exact S|contradiction|right;left;exact G|right;right;exact G].
Qed.
Lemma ends_at7 k : 9<=k -> k mod 4=1 -> LinePass (k-4) \/ lateStop (k-4) \/ goneStop (k-4) \/ leanStop (k-4) -> stepFrom (k-4) \/ ROOT_three_high k \/ rowsGapL5 k.
Proof.
 intros K9 K41 H. pose proof (lin3yb1_line.level_four k K9) as E. pose proof (four_ends7 (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) H) as F. rewrite E in F. unfold lin3yb7_w_yb1_line6.rowsGapL5. tauto.
Qed.
Theorem line_rests7 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>ROOT_three_high j \/ rowsGapL5 j) k.
Proof. intros K9 K41. pose proof (ends_at7 k K9 K41) as F. unfold lin3xw5_use.lineRests. cbv zeta. split;[|split];intro H;apply F;tauto. Qed.
Theorem line_level7 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ lineGap3 k \/ ROOT_three_high k \/ rowsGapL5 k.
Proof.
 intros K9 K41. pose proof (lin3ya1_rung.line_off_gaps6 _ k K9 K41 (line_rests7 k K9 K41)) as C. unfold lin3ya1_rung.lineGap6 in C. unfold lineGap3.
 assert (Le:lin3xw5_cover.LINE_lean k -> lin3ex1_levels.stepAt k \/ ROOT_three_high k \/ rowsGapL5 k).
 { intro H. pose proof (lin3yb1_line.level_four k K9) as E. assert (LS:leanStop (k-4)) by (apply lin3xx2_cover.lean_kind;rewrite E;assumption).
   destruct (ends_at7 k K9 K41 ltac:(tauto)) as [S|G];[left;exact (lin3ya1_cond.line_stepAt k K9 K41 S)|right;exact G]. }
 tauto.
Qed.
Theorem gap7_in k : ROOT_three_high k \/ rowsGapL5 k -> lin3yb7_w_yb1_line6.rootGap6 k \/ rowsGapL5 k.
Proof. unfold lin3yb7_w_yb1_line6.rootGap6. tauto. Qed.
