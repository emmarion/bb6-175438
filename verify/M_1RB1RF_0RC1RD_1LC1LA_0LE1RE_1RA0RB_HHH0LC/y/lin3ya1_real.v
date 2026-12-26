(* lin3ya1_real (stage lin3ya1, by hand): WHOLE GAP LISTS OF lin3ya1_final THAT ARE FALSE AT REAL LEVELS: the child's at 96 and 288 (lin3ya4_cover3.false96, false288), the line's at 97 and 133 (lin3yb1_ctls.out97, out133, and offT here for the stop).
   gap_false.. : so gapK is false there.   Pinch and fold: OPEN, no level is shown.
   child_sub : childGapF implies lin3ya4's older list KIDGAP2, or the MergeFour band, which a table with stop Four excludes (four_band).
   So childGapF is not a list that is true everywhere.  No level, no step bound. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3xv1_kid lin3xv1_cover lin3xv3_cover lin3xw1_cover lin3xw6_cover lin3ya4_cover2 lin3ya4_cover3 lin3e787_stop lin3e699_pin lin3e699_guard lin3e83_law lin3xs2_l288.
From L3 Require lin3ya0_width lin3yb1_ctls lin3exe_line97 lin3ex6u_line133 lin3ya0_z_w48_c_y01g_num lin3xw5_cover lin3xw5_quad lin3h92_meter lin3ex6u_base.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3ya1_final.
Local Open Scope nat_scope.
Theorem child_sub k : k mod 4=0 -> childGapF k -> lin3ya4_cover2.KIDGAP2 k \/ lin3xv1_kid.KID_merge_four k.
Proof.
 intros M H. unfold childGapF,kidStopF,kidRowF,rowDate,fourGap,lin3ya4_cover3.KIDROOT3,lin3ya4_cover3.KID_miss_thin in H. rewrite M in H. cbn [Nat.eqb] in H.
 unfold lin3ya4_cover2.KIDGAP2,lin3ya4_cover2.KIDSTOP2,lin3ya4_cover2.KIDROOT2,lin3xw1_cover.KIDROWS.
 assert (F:chainGap k (lin3e699_pin.measured k (lin3e699_guard.lastTurn k)) (lin3xv3_cover.lateT k) -> lin3xv1_cover.GAP_four k).
 { intros ((A & B) & _). assert (P:(0<2^lin3e83_law.pK k)%Z) by (apply Z.pow_pos_nonneg;[reflexivity|rewrite scale_ok;apply scale_nn]). unfold lin3xv1_cover.GAP_four. cbv zeta. clear - A B P. lia. }
 tauto.
Qed.
Theorem four_band n0 z r : commonT n0 z r=true -> gS r=Four -> ~lin3xv1_kid.KID_merge_four (level (S n0)).
Proof.
 intros T St G. destruct (reg_parts n0 z r T) as (_ & _ & _ & SP & _). rewrite St in SP. destruct SP as (Ch & _). unfold lin3e787_stop.chooseStop in Ch. cbv zeta in Ch.
 set (k:=level (S n0)) in *. set (y:=lin3e699_pin.measured k (lin3e699_guard.lastTurn k)) in *.
 destruct (Z.leb_spec (2^lin3e83_law.pK k) (5*y)) as [|E1];[discriminate|]. destruct (Z.leb_spec (2^lin3e83_law.pK k) (5*1021*y)) as [|E2];[discriminate|].
 destruct (Z.leb_spec (2^lin3e83_law.pK k) (160*1021*y)) as [|E3];[discriminate|]. destruct (Z.leb_spec (2^lin3e83_law.pK k) (5*256*1021*y)) as [|E4];[discriminate|].
 destruct (Z.leb_spec (2^lin3e83_law.pK k) (5*1021*256*1021*y)) as [E5|];[|discriminate].
 unfold lin3xv1_kid.KID_merge_four in G. cbv zeta in G. fold y in G. clear - G E5. lia.
Qed.
Theorem child_false96 : ~childGapF 96.
Proof. intro H. destruct (child_sub 96 eq_refl H) as [G|G];[exact (lin3ya4_cover3.false96 G)|exact (four_band 91 89 lin3ya4_cover3.table96 lin3ya4_cover3.common96 eq_refl G)]. Qed.
Theorem child_false288 : ~childGapF 288.
Proof. intro H. destruct (child_sub 288 eq_refl H) as [G|G];[exact (lin3ya4_cover3.false288 G)|exact (four_band 283 281 lin3xs2_l288.table lin3ya4_cover3.common288 eq_refl G)]. Qed.
(* THE LINE'S STOP: 2^pK / w against the ends of the four gaps; w = 266864896 y, y = measuredL k (lastTurnL k) *)
Section Off.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope Z_scope.
Local Notation under := lin3ya0_z_w48_c_y01g_num.underT.
Local Notation over := lin3ya0_z_w48_c_y01g_num.overT.
Definition offT (k:nat) (Q:Z) : bool :=
 if (if over k Q (60*1021) 13 then true else under k Q (19208*1021) 4091) then (if over k Q (60*266864896) 13 then true else under k Q (2026*266864896) 100) else false.
Theorem off_sound N Q : lin3ya0_z_w48_c_y01g_num.turnT (level N) Q=true -> offT (level N) Q=true -> (9<=level N)%nat -> (level N mod 4=1)%nat -> ~lineGapF (level N).
Proof.
 intros Tu T K9 M G. pose proof (lin3xw5_cover.lean_range N K9 M) as Lr. destruct (lin3ya0_z_w48_c_y01g_num.band_base N Q Tu) as (E & Y & P).
 pose proof (fun c a C A=>lin3ya0_z_w48_c_y01g_num.under_ok _ _ Q E Y c a C A) as U. pose proof (fun c a C A=>lin3ya0_z_w48_c_y01g_num.over_ok _ _ Q E Y c a C A) as O.
 assert (G':lin3xw5_cover.LINE_two (level N) \/ fourGap (level N) \/ LINE_strip (level N) \/ (14999*(266864896*lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N)))<1000*2^lin3e83_law.pK (level N) /\ 100*2^lin3e83_law.pK (level N)<2026*(266864896*lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N))))).
 { unfold lineGapF in G. destruct G as [G|[G|[G|G]]];[tauto|tauto|tauto|pose proof (Lr G);tauto]. }
 clear G Lr. rename G' into G.
 unfold LINE_strip,fourGap,chainGap,lin3xw5_cover.LINE_two,lin3xw5_quad.LINE_quad in G. rewrite M in G. cbn [Nat.eqb] in G. cbv zeta in G.
 assert (A0:0<2^lin3e83_law.pK (level N)) by (apply Z.pow_pos_nonneg;[reflexivity|rewrite scale_ok;apply scale_nn]).
 unfold offT in T.
 assert (T1:13*2^lin3e83_law.pK (level N)<=60*1021*lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N)) \/ 19208*1021*lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N))<=4091*2^lin3e83_law.pK (level N)).
 { destruct (over (level N) Q (60*1021) 13) eqn:H1;[left;exact (O (60*1021) 13 ltac:(clear;lia) ltac:(clear;lia) H1)|]. destruct (under (level N) Q (19208*1021) 4091) eqn:H2;[right;exact (U (19208*1021) 4091 ltac:(clear;lia) ltac:(clear;lia) H2)|discriminate T]. }
 assert (T2:13*2^lin3e83_law.pK (level N)<=60*266864896*lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N)) \/ 2026*266864896*lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N))<=100*2^lin3e83_law.pK (level N)).
 { destruct (if over (level N) Q (60*1021) 13 then true else _);[|discriminate T]. destruct (over (level N) Q (60*266864896) 13) eqn:H1;[left;exact (O (60*266864896) 13 ltac:(clear;lia) ltac:(clear;lia) H1)|right;exact (U (2026*266864896) 100 ltac:(clear;lia) ltac:(clear;lia) T)]. }
 revert G T1 T2 A0 P. generalize (lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N))) (2^lin3e83_law.pK (level N)). clear. intros y A G T1 T2 A0 P.
 destruct G as [G|[(G & _)|[(G & _)|G]]];[lia|lia| |lia]. destruct G as [(_ & G)|(_ & [G|G])];lia.
Qed.
End Off.
Local Existing Instance lin3ya0_width.w1024.
Lemma stop97 : ~lineGapF 97.
Proof. refine (off_sound 93 (lin3ex6u_base.lQ lin3exe_line97.r97) _ _ _ eq_refl);[vm_cast_no_check (eq_refl true)|vm_cast_no_check (eq_refl true)|apply Nat.leb_le;reflexivity]. Qed.
Lemma stop133 : ~lineGapF 133.
Proof. refine (off_sound 129 (lin3ex6u_base.lQ lin3ex6u_line133.r133) _ _ _ eq_refl);[vm_cast_no_check (eq_refl true)|vm_cast_no_check (eq_refl true)|apply Nat.leb_le;reflexivity]. Qed.
Theorem line_false97 : ~lineGapK 97. Proof. destruct lin3yb1_ctls.out97 as (A & B). intros [G|[G|G]];[exact (stop97 G)|exact (A G)|exact (B G)]. Qed.
Theorem line_false133 : ~lineGapK 133. Proof. destruct lin3yb1_ctls.out133 as (A & B). intros [G|[G|G]];[exact (stop133 G)|exact (A G)|exact (B G)]. Qed.
(* the whole list of the level *)
Theorem gap_false96 : ~gapK 96. Proof. exact child_false96. Qed.
Theorem gap_false288 : ~gapK 288. Proof. exact child_false288. Qed.
Theorem gap_false97 : ~gapK 97. Proof. exact line_false97. Qed.
Theorem gap_false133 : ~gapK 133. Proof. exact line_false133. Qed.
