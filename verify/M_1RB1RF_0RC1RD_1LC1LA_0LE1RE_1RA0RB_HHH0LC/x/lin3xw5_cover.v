(* lin3xw5_cover (stage lin3xw5, by hand): THE LINE'S STOP COVER, k = level N = 1 mod 4, every k >= 9; no level cap, no number width, no test as a hypothesis.
   A = 2^pK k, y = measuredL k (lastTurnL k), x = 1021 y, w = 266864896 y; R = A/y, A/x, A/w by the mode.
   LineGood N : one of the three endings that lin3ya7_rest turns into a level step for any root and table: LinePass (pass_rest), lateStop (late_rest), goneStop (gone_rest).
   line_stop_cover : LineGood N, or LINE_two, LINE_four, LINE_merge_five, LINE_merge_one, LINE_lean of the level.
   line_stop_kinds : the same with lin3ya3_lstop.LineStopAt as the good case; then LINE_lean does not appear, because fourLift holds there; but its exit speaks of no root there (see exit_vacuous, good_exit).
   No conclusion of the form "exists mm fr qe, lineExit N mm fr qe" is used as the good case: exit_vacuous shows it holds for every level, with a size over the limit.
   Not a statement that the machine never halts. *)
From L3 Require lin3e308_gate lin3e787_stop lin3e714_train lin3e716_iter lin3e659_bound lin3e653_find lin3e573_order lin3e9_unit lin3e223_place lin3e227_upper lin3e93_sweep lin3e257_measured lin3h15_e504_hist lin3h05_origin lin3h70_root lin3h94_tail lin3f27_link lin3i39_rows lin3i08_join lin3e41_tow.
From L3 Require lin3x03_tape lin3x07_short lin3x07_four lin3x32_one lin3x31_line lin3x28_full lin3x28_turn lin3x14_turn lin3xe1_wire lin3xs6_z_x07_site lin3xs6_z_x07_four lin3xs6_z_x07_short lin3xs6_z_x28_full lin3xs6_z_xi3_wake lin3xi3_rest lin3xs8_lband lin3xj2_room lin3xj2_pass lin3ya0_z_xj2_pass lin3xm9_room lin3xm9_pass lin3ya0_z_xm9_pass.
From L3 Require lin3xh4_pass lin3ya3_z_xs4_line lin3ya3_z_xt6_line lin3xt6_lnum lin3ya8_z_xu5_lnum lin3xu9_line lin3ya8_z_xu9_line lin3ya3_lstop lin3ya7_exit lin3ya7_rest.
From Coq Require Import Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e83_law lin3e221_loop lin3h92_meter lin3xw5_facts.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation upk k := (lin3e223_place.upperP k).
Local Notation LinePass := lin3ya3_z_xs4_line.LinePass.
Local Notation latePass := lin3ya7_exit.latePass.
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Notation lineExit := lin3ya7_exit.lineExit.
Local Notation qeShort := lin3x07_short.qeShort.
Local Notation qeLift := lin3xs6_z_x07_four.qeLift.
Local Notation LineStopAt := lin3ya3_lstop.LineStopAt.
Local Opaque Yq pK lin3e35_kap.P0K lastTurnL measuredL.
(* THE MODE OF THE LINE'S LAST TURN: lin3e787_stop.chooseStop with the line's own measure *)
Definition chooseL (k:nat) : lin3e787_stop.stopKind := let y:=measuredL k (lastTurnL k) in let a:=(2^pK k)%Z in
 if (a<=?5*y)%Z then lin3e787_stop.CrossOne else if (a<=?5*1021*y)%Z then lin3e787_stop.CrossTwo else if (a<=?160*1021*y)%Z then lin3e787_stop.MergeTwo else
 if (a<=?5*256*1021*y)%Z then lin3e787_stop.CrossThree else if (a<=?5*1021*256*1021*y)%Z then lin3e787_stop.CrossFour else lin3e787_stop.MergeFour.
(* THE GAPS *)
(* CrossTwo, 60/13 < R < 19208/4091 = 4.69519 *)
Definition LINE_two (k:nat) : Prop := let x:=(1021*measuredL k (lastTurnL k))%Z in (60*x<13*2^pK k /\ 4091*2^pK k<19208*x)%Z.
(* CrossFour, 60/13 < R <= 5 *)
Definition LINE_four (k:nat) : Prop := let w:=(266864896*measuredL k (lastTurnL k))%Z in (60*w<13*2^pK k /\ 2^pK k<=5*w)%Z.
(* MergeFour, k = 5 mod 8, 5 < R <= 75/11 *)
Definition LINE_merge_five (k:nat) : Prop := let w:=(266864896*measuredL k (lastTurnL k))%Z in k mod 8=5 /\ (5*w<2^pK k /\ 11*2^pK k<=75*w)%Z.
(* MergeFour, k = 1 mod 8, both ends of the collision band: 5 < R < 24000/4450 = 5.39326 and 24000/4212 = 5.69801 < R <= 75/11 *)
Definition LINE_merge_one (k:nat) : Prop := let w:=(266864896*measuredL k (lastTurnL k))%Z in k mod 8=1 /\
 ((5*w<2^pK k /\ 4450*2^pK k<24000*w) \/ (24000*w<4212*2^pK k /\ 11*2^pK k<=75*w))%Z.
(* MergeFour, 75/11 < R <= 160, the price of marker 0 at the visit after the last turn strictly between the kept bound and the toll *)
Definition LINE_lean (k:nat) : Prop := let w:=(266864896*measuredL k (lastTurnL k))%Z in (75*w<11*2^pK k /\ 2^pK k<=160*w)%Z /\
 (AP (upk k)<mark0 k (S (lastTurnL k))<tollL (upk k))%Z.
(* THE GOOD CASE *)
Definition lateStop (N:nat) : Prop := latePass N /\ (lin3ya3_lstop.lastValue N<=AP (upk (level N)))%Z.
Definition LineGood (N:nat) : Prop := LinePass N \/ lateStop N \/ goneStop N.
Section Line.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Local Notation y := (measuredL (level N) (lastTurnL (level N))).
Local Notation A := (2^pK (level N))%Z.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma K7 : 7<=k. Proof. clear - K9. lia. Qed.
Lemma K8 : 8<=k. Proof. clear - K9. lia. Qed.
Lemma FD : lin3h05_origin.first_dateO true k<=Q. Proof. exact (date_line k K8). Qed.
Lemma YP : (0<y)%Z. Proof. exact (y_pos k K7). Qed.
Lemma one_pass : (A<=5*y)%Z -> LinePass N.
Proof.
 intro H. destruct (lin3ya8_z_xu5_lnum.line_one_whole N K41 K9 FD YP H) as (fr & Pa). exists fr,(qeShort N). split;[exact Pa|]. split;[apply le_n|apply Nat.le_add_r].
Qed.
Lemma two_pass : (5*y<A -> 13*A<=60*(1021*y))%Z -> (5*y<A)%Z -> LinePass N.
Proof.
 intros H Lo. specialize (H Lo). pose proof YP as P.
 assert (G:lin3xm9_pass.twoGates N) by (apply (lin3xm9_pass.two_gates N K7 FD P Lo);clear - H P;lia).
 assert (Ro:lin3xm9_room.twoRoomL N) by (apply (lin3xm9_room.lean_roomTwo N K7 FD P Lo);unfold lin3xm9_room.twoEdge;clear - H;lia).
 destruct (lin3ya0_z_xm9_pass.pass_two_lean N K41 K9 FD G Ro) as [Pa|Pa];do 2 eexists;(split;[exact Pa|]);rewrite (lin3x32_one.size_two _ K9 K41);(split;[apply le_n|apply Nat.le_add_r]).
Qed.
Lemma drop_pass : (19208*(1021*y)<=4091*A)%Z -> (11*A<75*(1021*y))%Z -> LinePass N.
Proof.
 intros H L. do 2 eexists. split;[exact (lin3ya8_z_xu9_line.pass_dropF N K41 K9 FD (lin3xu9_line.line_two_drop N K7 FD YP H L))|exact (lin3xh4_pass.size_short2 N)].
Qed.
Lemma full_two_pass : (75*(1021*y)<11*A)%Z -> (A<=160*(1021*y))%Z -> LinePass N.
Proof.
 intros L H. do 2 eexists. split;[exact (lin3xs6_z_x28_full.pass_fullF N K41 K9 FD (lin3x28_turn.line_two_fullN N K7 FD YP L H))|exact (lin3x31_line.qe_near N)].
Qed.
Lemma three_pass : (160*1021*y<A)%Z -> (A<=5*256*1021*y)%Z -> LinePass N.
Proof.
 intros L H. pose proof (lin3x31_line.qe_near N) as Nr.
 destruct (lin3ya3_z_xt6_line.pass_three_any N K41 K9 FD (lin3xt6_lnum.line_three_spec N K7 FD YP L H)) as [Pa|Pa];do 2 eexists;(split;[exact Pa|]);[|exact Nr].
 revert Nr. unfold lin3x28_full.qeFull,lin3x28_full.frontFull,lin3x07_short.qeShort. destruct (Nat.even _);cbn [lin3x03_tape.slack];clear;lia.
Qed.
Lemma four_pass : (5*256*1021*y<A)%Z -> (13*A<=60*(266864896*y))%Z -> LinePass N.
Proof.
 intros L H. pose proof YP as P. do 2 eexists. split.
 - refine (lin3ya0_z_xj2_pass.pass_four_lean N K41 K9 FD (lin3xj2_pass.four_spec N K7 FD P L _) (lin3xj2_room.lean_roomL N K7 FD P L _)).
   + clear - H P. lia.
   + unfold lin3xj2_room.leanEdge. clear - H. lia.
 - rewrite (lin3xe1_wire.size_four _ K9 K41). clear. lia.
Qed.
Lemma coll_pass : k mod 8=1 -> (4212*A<=24000*(266864896*y))%Z -> (24000*(266864896*y)<=4450*A)%Z -> LinePass N.
Proof.
 intros M L H. destruct (lin3xi3_rest.line_cell N K7 FD YP L H) as (C1 & C2).
 assert (Ev:Nat.even (lin3h94_tail.turnsLeftO true (S N) (S (S (S (S (lin3h05_origin.pairsO true Q))))))=false).
 { pose proof (Nat.div_mod_eq k 8) as D. rewrite M in D. rewrite (lin3x07_four.turns_four_even N (2*(k/8)-1) ltac:(clear - D K9;lia) K9).
   destruct (k/8) as [|j] eqn:Ej;[exfalso;clear - D K9;lia|]. replace (2*S j-1) with (S (2*j)) by (clear;lia). rewrite Nat.even_succ,<-Nat.negb_even,Nat.even_mul. reflexivity. }
 do 2 eexists. split;[exact (lin3xs6_z_xi3_wake.pass_collF N K41 K9 FD C1 C2 Ev)|]. change (lin3xs6_z_x07_short.qeShort N) with (qeShort N). split;[apply le_S,le_n|]. clear. lia.
Qed.
(* MergeFour above 75/11: the walk after the stop does not depend on marker 0 *)
Lemma full_line : (75*(266864896*y)<11*A)%Z -> (A<=160*(266864896*y))%Z -> lin3xs8_lband.fullLine N.
Proof. intros L H. exact (lin3xs8_lband.full_of_price N K7 FD (lin3xs8_lband.line_full_price N K7 FD YP L H)). Qed.
Lemma full_late : (75*(266864896*y)<11*A)%Z -> (A<=160*(266864896*y))%Z -> lateStop N \/ goneStop N \/ LINE_lean k.
Proof.
 intros L H. pose proof (lin3ya7_exit.late_full N K41 K9 (full_line L H)) as LP.
 destruct (Z_lt_le_dec (AP (upk k)) (mark0 k (S Q))) as [B|B];[|left;exact (conj LP B)].
 destruct (Z_lt_le_dec (mark0 k (S Q)) (tollL (upk k))) as [T|T];[right;right;exact (conj (conj L H) (conj B T))|].
 right;left. split;[exact LP|]. split;[exact T|]. apply (fee_next k K9). pose proof YP as P. clear - L P. lia.
Qed.
(* 3 does not divide 2^pK k, so the edge 75/11 is never hit *)
Lemma no_edge v : (11*A<>75*v)%Z.
Proof.
 assert (M:forall p,(0<=p -> 2^p mod 3<>0)%Z).
 { intros p H. assert (E:(2^p mod 3=1 \/ 2^p mod 3=2)%Z);[|clear - E;lia]. revert p H. apply natlike_ind;[left;reflexivity|]. intros x Hx IH. rewrite Z.pow_succ_r by exact Hx. rewrite Z.mul_mod by discriminate. destruct IH as [-> | ->];[right|left];reflexivity. }
 pose proof (M (pK k) ltac:(pose proof (scale_nine k K9);lia)) as H. revert H. generalize A. clear. intros a H E. apply H. clear H. assert (a mod 3=(11*a-75*v+3*(25*v)-3*(3*a)-a) mod 3)%Z by (f_equal;lia). lia.
Qed.
Lemma mod_eight : k mod 8=1 \/ k mod 8=5.
Proof. pose proof (Nat.div_mod_eq k 4). pose proof (Nat.div_mod_eq k 8). pose proof (Nat.mod_upper_bound k 8 ltac:(discriminate)). rewrite K41 in *. lia. Qed.
Theorem low_modes : (A<=5*(266864896*y))%Z -> LinePass N \/ LINE_two k \/ LINE_four k.
Proof.
 intro Top. pose proof YP as P. pose proof (no_edge (1021*y)) as NE.
 destruct (Z_lt_le_dec (5*y) A) as [H1|H1];[|left;exact (one_pass H1)].
 destruct (Z_lt_le_dec (60*(1021*y)) (13*A)) as [H2|H2];[|left;exact (two_pass (fun _=>H2) H1)].
 destruct (Z_lt_le_dec (4091*A) (19208*(1021*y))) as [H3|H3];[right;left;exact (conj H2 H3)|].
 destruct (Z_lt_le_dec (11*A) (75*(1021*y))) as [H4|H4];[left;exact (drop_pass H3 H4)|].
 destruct (Z_lt_le_dec (160*(1021*y)) A) as [H5|H5];[|left;apply (full_two_pass);[clear - H4 NE;lia|exact H5]].
 destruct (Z_lt_le_dec (5*256*1021*y) A) as [H6|H6];[|left;apply three_pass;[clear - H5;lia|exact H6]].
 destruct (Z_lt_le_dec (60*(266864896*y)) (13*A)) as [H7|H7];[right;right;exact (conj H7 Top)|left;exact (four_pass H6 H7)].
Qed.
Theorem merge_mode : (5*(266864896*y)<A)%Z -> (11*A<=75*(266864896*y))%Z -> LinePass N \/ LINE_merge_five k \/ LINE_merge_one k.
Proof.
 intros L H. destruct mod_eight as [M|M];[|right;left;exact (conj M (conj L H))].
 destruct (Z_lt_le_dec (4450*A) (24000*(266864896*y))) as [H1|H1];[right;right;split;[exact M|left;exact (conj L H1)]|].
 destruct (Z_lt_le_dec (24000*(266864896*y)) (4212*A)) as [H2|H2];[right;right;split;[exact M|right;exact (conj H2 H)]|].
 left. exact (coll_pass M H2 H1).
Qed.
Theorem line_stop_cover : LineGood N \/ LINE_two k \/ LINE_four k \/ LINE_merge_five k \/ LINE_merge_one k \/ LINE_lean k.
Proof.
 unfold LineGood. pose proof (proj1 (turn_lineL k K8)) as Top.
 destruct (Z_lt_le_dec (5*(266864896*y)) A) as [H1|H1];[|pose proof (low_modes H1);tauto].
 destruct (Z_lt_le_dec (75*(266864896*y)) (11*A)) as [H2|H2];[pose proof (full_late H2 Top);tauto|pose proof (merge_mode H1 H2);tauto].
Qed.
(* THE SAME WITH THE THREE KINDS OF lin3ya3_lstop: under R = 14.999 the toll holds (KFull), over R = 9 the lift law holds (KLift).  So "marker 0 still saved, R <= 9" is empty. *)
Theorem full_kinds : (75*(266864896*y)<11*A)%Z -> (A<=160*(266864896*y))%Z -> LineStopAt N.
Proof.
 intros L H. pose proof YP as P. destruct (Z_lt_le_dec (9*(266864896*y)) A) as [H9|H9].
 - exists lin3ya3_lstop.KLift. exact (lin3x07_four.lift_of_price N K7 FD (lin3x14_turn.line_four_price N K7 FD P (Z.lt_le_incl _ _ H9) H)).
 - exists lin3ya3_lstop.KFull. split;[exact (full_line L H)|]. split;[exact (toll_next k K9 ltac:(clear - H9 P;lia))|exact (fee_next k K9 ltac:(clear - L P;lia))].
Qed.
Theorem line_stop_kinds : LineStopAt N \/ LINE_two k \/ LINE_four k \/ LINE_merge_five k \/ LINE_merge_one k.
Proof.
 assert (Ps:LinePass N -> LineStopAt N) by (intro H;exists lin3ya3_lstop.KPass;exact H). pose proof (proj1 (turn_lineL k K8)) as Top.
 destruct (Z_lt_le_dec (5*(266864896*y)) A) as [H1|H1];[|pose proof (low_modes H1);tauto].
 destruct (Z_lt_le_dec (75*(266864896*y)) (11*A)) as [H2|H2];[left;exact (full_kinds H2 Top)|pose proof (merge_mode H1 H2);tauto].
Qed.
(* where the lean gap lies: 14.999 < R < 20.26 *)
Theorem lean_range : LINE_lean k -> (14999*(266864896*y)<1000*A /\ 100*A<2026*(266864896*y))%Z.
Proof.
 intros (_ & B & T). split.
 - destruct (Z_lt_le_dec (14999*(266864896*y)) (1000*A)) as [H|H];[exact H|pose proof (toll_next k K9 H);lia].
 - destruct (Z_lt_le_dec (100*A) (2026*(266864896*y))) as [H|H];[exact H|pose proof (kept_next k K9 H);lia].
Qed.
(* the mode of each gap *)
Ltac modes := unfold chooseL;cbv zeta;pose proof YP as P;repeat match goal with |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b);[try reflexivity;exfalso;lia|] end;try reflexivity;exfalso;lia.
Theorem gap_modes : (LINE_two k -> chooseL k=lin3e787_stop.CrossTwo) /\ (LINE_four k -> chooseL k=lin3e787_stop.CrossFour) /\ (LINE_merge_five k -> chooseL k=lin3e787_stop.MergeFour) /\ (LINE_merge_one k -> chooseL k=lin3e787_stop.MergeFour) /\ (LINE_lean k -> chooseL k=lin3e787_stop.MergeFour).
Proof.
 unfold LINE_two,LINE_four,LINE_merge_five,LINE_merge_one,LINE_lean. cbv zeta. repeat split.
 - intros (H1 & H2). modes.
 - intros (H1 & H2). modes.
 - intros (_ & H1 & H2). modes.
 - intros (_ & [(H1 & H2)|(H1 & H2)]);modes.
 - intros ((H1 & H2) & _). modes.
Qed.
End Line.
(* WHAT THE GOOD CASE GIVES *)
Lemma exit_vacuous n mm fr : lineExit n mm fr (lin3e714_train.limit (upk (level n))).
Proof. intros CR h B _ _ _ _ _ Z. exfalso. revert Z. generalize (lin3e714_train.limit (upk (level n))). intros. lia. Qed.
(* an exit at visit S QE whose marker 0 is kept at QE, with its size *)
Theorem good_exit N : 9<=level N -> level N mod 4=1 -> LineGood N -> exists QE fr qe,
 lineExit N (S QE) fr qe /\ fr<>lin3f27_link.FV /\ (mark0 (level N) QE<=AP (upk (level N)))%Z /\
 ((QE=lastTurnL (level N) /\ (qeShort N<=qe<=qeShort N+8 \/ qe=qeLift N+upk (level N)+3)) \/ (QE=S (lastTurnL (level N)) /\ qe=qeLift N)).
Proof.
 intros K9 K41 H. assert (K7:7<=level N) by (clear - K9;lia). pose proof (kept_at_last (level N) K9) as Kl. destruct H as [(fr & qe & Pa & Sz)|[(LP & V)|(LP & To & Fe)]].
 - exists (lastTurnL (level N)),(lin3x03_tape.settle fr),qe. split;[exact (lin3ya7_exit.exit_pass N K7 fr qe Pa)|]. split;[destruct fr;discriminate|]. split;[exact Kl|]. left. split;[reflexivity|left;exact Sz].
 - do 3 eexists. split;[exact (lin3ya7_exit.exit_late N K7 LP)|]. split;[destruct (Nat.even _);discriminate|]. split;[exact V|]. right. split;reflexivity.
 - do 3 eexists. split;[exact (lin3ya7_exit.exit_gone N K7 LP To Fe)|]. split;[discriminate|]. split;[exact Kl|]. left. split;[reflexivity|right;reflexivity].
Qed.
(* the exit is not empty: with a ready root the saved count is positive at its visit *)
Theorem exit_alive N CR h QE : 9<=level N -> lin3ya7_exit.readyAt N CR h -> lastTurnL (level N)<=QE -> (mark0 (level N) QE<=AP (upk (level N)))%Z -> 0<lin3ya7_exit.savedAt N CR h (S QE).
Proof.
 intros K9 RR L V. pose proof (proj2 (proj2 RR)) as Late. pose proof (turn_late (level N) ltac:(clear - K9;lia)) as TL.
 rewrite (lin3ya7_exit.saved_next N CR h QE ltac:(clear - Late L;lia)). unfold lin3e659_bound.wideMarker.
 match goal with |- 0<lin3e653_find.boundary_at ?ok ?m => pose proof (lin3e653_find.boundary_spec ok m) as (_ & E & _);set (u:=lin3e653_find.boundary_at ok m) in *;assert (M:0<m) end.
 { clear - TL L. try (apply Nat.div_str_pos;lia). all:try lia. }
 destruct u as [|u];[|clear;lia]. exfalso. destruct E as [E|E];[clear - E M;lia|]. cbv beta in E. apply Z.leb_gt in E. unfold mark0 in V. rewrite <-(lin3i08_join.root_scale (level N)) in V. clear - V E. lia.
Qed.
