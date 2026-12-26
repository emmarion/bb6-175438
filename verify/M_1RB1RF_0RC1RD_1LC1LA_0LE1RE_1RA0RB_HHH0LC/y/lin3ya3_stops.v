(* lin3ya3_stops, by hand (stage lin3ya3): EVERY LINE STOP AS ONE TEST PER KIND, and as an exit.
   KPass passS: the eleven bands of passM (lean CrossTwo and lean CrossFour are two of them: twoLeanT, fourLeanT), CrossOne whole band with its lean head (lin3xu5), MergeTwo / CrossTwo over the drop (lin3xu9) and over the word (lin3xu4), MergeFour with the shorter child (lin3ya5_test.quadLT).
   KLift: bandT; KFull: fullPass (lin3ya3_lstop).  stopS kd is the test of a kind.
   stop_exits: from the last turn and the level's numbers alone, an exit lin3ya7_exit.lineExit at the last turn or one later.
   The line over them is lin3ya7_incl.lineV with these tests (lin3ya3_wire.lineS).
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith ZArith Bool.
From L3 Require lin3ya0_width lin3f27_link lin3h92_meter lin3xh0_line lin3ya0_z_w48_c_y01g_num lin3ya0_z_exeb_level lin3ya3_z_xu1_pass lin3ya8_z_xu4_line lin3ya8_z_xu5_lnum lin3ya8_z_xu9_line lin3ya8_z_xu9_lpass lin3ya5_test.
From L3 Require Import lin3e221_loop lin3ex6u_base lin3ya0_free lin3ya3_line lin3ya3_lstop lin3ya7_exit lin3ya7_rest.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
(* KPass stops, each from level facts alone *)
Theorem one_pass : passK KPass lin3ya8_z_xu5_lnum.oneAnyT.
Proof. intros N Q K9 K41 Tu H. exact (lin3ya8_z_xu5_lnum.line_one_part N Q K9 K41 Tu H). Qed.
Theorem drop_pass : passK KPass lin3ya8_z_xu9_line.dropT.
Proof. intros N Q K9 K41 Tu H. exact (lin3ya8_z_xu9_lpass.line_drop_pass N Q K9 K41 Tu H). Qed.
Theorem word_pass : passK KPass lin3ya8_z_xu4_line.wordT.
Proof. intros N Q K9 K41 Tu H. do 2 eexists. exact (lin3ya8_z_xu4_line.pass_word N Q K9 Tu K41 H). Qed.
Theorem old_pass : passK KPass lin3ya3_z_xu1_pass.passM. Proof. exact (pass0 _ passM_sound). Qed.
Definition passS : passTest := orP lin3ya3_z_xu1_pass.passM (orP lin3ya8_z_xu5_lnum.oneAnyT (orP lin3ya8_z_xu9_line.dropT (orP lin3ya8_z_xu4_line.wordT lin3ya5_test.quadLT))).
Theorem passS_ok : passK KPass passS.
Proof. exact (orPK _ _ _ old_pass (orPK _ _ _ one_pass (orPK _ _ _ drop_pass (orPK _ _ _ word_pass lin3ya5_test.quad_line_ok)))). Qed.
Theorem lift_pass : passK KLift lin3ya0_z_exeb_level.bandT. Proof. exact (pass1 _ band_sound). Qed.
(* the test of a kind *)
Definition stopS (kd:lineKind) : passTest := match kd with KPass => passS | KLift => lin3ya0_z_exeb_level.bandT | KFull => fullPass end.
Theorem stopS_ok kd : passK kd (stopS kd).
Proof. destruct kd;[exact passS_ok|exact lift_pass|exact full_pass]. Qed.
(* as instances of lineExit *)
Theorem stop_exits kd N Q : 9<=level N -> level N mod 4=1 -> lin3ya0_z_w48_c_y01g_num.turnT (level N) Q=true -> stopS kd (level N) Q=true ->
 exists mm fr qe,lineExit N mm fr qe /\ fr<>lin3f27_link.FV /\ (mm=S (lin3h92_meter.lastTurnL (level N)) \/ mm=S (S (lin3h92_meter.lastTurnL (level N)))).
Proof. intros K9 K41 Tu H. exact (exit_kind N kd K9 K41 (stopS_ok kd N Q K9 K41 Tu H)). Qed.
Theorem passM_in k Q : lin3ya3_z_xu1_pass.passM k Q=true -> stopS KPass k Q=true.
Proof. intro H. cbn [stopS]. unfold passS,orP. rewrite H. reflexivity. Qed.
End WidthS.
