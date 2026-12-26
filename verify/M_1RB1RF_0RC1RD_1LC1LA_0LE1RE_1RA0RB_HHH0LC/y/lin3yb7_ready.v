(* lin3yb7_ready (stage lin3yb7): THE DATE PREMISE OF THE LINE'S ROW LAWS.
   dateOK k i u : 13 <= u and lin3xy9_clock.readyAt k i (u-2) (two dates earlier: lin3yb7_w_xz0_cell reads the slot at u-3); date_ready : readyAt k i u.  It replaces 8*k+400 <= h (u = thirdDate h + q), 2*(8k+64+8i) <= u and the age.
   date_old, date_big, date_len : the old premises give it.   date_up : a later date keeps it.   date_lean : the four lean facts.   date_age : lin3ex6u_y01h_orbit.age_all's conclusion.
   date_root : EVERY row of the line has it, k >= 9 (lin3xy9_clock.line_ready_root).  date_top : the same from the top date, any m.
   rowSlots : the slot half of rowSizes.  No level by itself, no step bound. *)
From L3 Require lin3ex6u_y01h_orbit lin3xy9_clock lin3xy9_top lin3xw7_ready lin3yb1_date lin3yb1_own lin3e565_seed lin3e565_tail lin3e579_speed lin3e38_lvl lin3e39_inst lin3e725_tag lin3e318_three lin3f56_lean lin3f27_link lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e41_tow.
Local Open Scope nat_scope.
Local Notation readyAt := lin3xy9_clock.readyAt.
Definition dateOK (k i u:nat) : Prop := 13<=u /\ readyAt k i (u-2).
Theorem date_ready k i u : dateOK k i u -> readyAt k i u.
Proof. intros (_ & H). exact (lin3xy9_clock.ready_up k i (u-2) u (Nat.le_sub_l _ _) H). Qed.
Theorem date_old k i u : 2*(8*k+64+8*i)<=u -> dateOK k i u.
Proof. intro H. split;[lia|]. exists (k+i+8). pose proof (lin3xy9_clock.two_pos i) as T. split;[nia|lia]. Qed.
Theorem date_big k i h q : i<=k -> 8*k+400<=h -> dateOK k i (lin3e565_seed.thirdDate h+q).
Proof. intros I H. apply date_old. unfold lin3e565_seed.thirdDate. lia. Qed.
Theorem date_len k i u : i<=k -> 9<=u -> 8*k+400<=lin3e565_tail.thirdLength u -> dateOK k i u.
Proof. intros I U9 H. apply date_old. unfold lin3e565_tail.thirdLength in H. pose proof (Nat.mul_div_le (u-9) 4). lia. Qed.
Theorem date_up k i u v : u<=v -> dateOK k i u -> dateOK k i v.
Proof. intros H (A & B). split;[lia|exact (lin3xy9_clock.ready_up k i (u-2) (v-2) ltac:(lia) B)]. Qed.
Theorem date_lean d r k i u : 7<=k -> i<=k -> dP d=lin3e38_lvl.PL k (S i) -> dlam d=lin3e39_inst.lamT i -> dkap d=lin3e39_inst.kapT k i ->
 lin3e725_tag.plainRow d r -> lin3e318_three.rapid d -> dateOK k i u ->
 lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u.
Proof. intros K I P L Kp A R H%date_ready. exact (lin3xy9_clock.ready_lean d r k i u K I P L Kp A R H). Qed.
Theorem date_age k d i u : dh d<=4*k+20 -> dateOK k i u -> S (dh d)<=lin3e579_speed.speed i*(u-u/2).
Proof. intros A H%date_ready. exact (lin3xy9_clock.ready_age k i u (dh d) A H). Qed.
Theorem date_root k i : 9<=k -> i+5<=k -> dateOK k (S i) (lin3yb1_date.lU k (lin3yb1_own.rootM k) i).
Proof.
 intros K I. destruct (lin3xy9_top.top_line k K) as (_ & _ & _ & _ & E & _).
 pose proof (lin3yb1_date.low_top k (lin3yb1_own.rootM k) ltac:(rewrite E;apply le_n) i I) as L. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as F. pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate)) as P.
 split;[lia|]. exists (13*4^(k-5-i)). split;[exact (lin3xw7_ready.room k i ltac:(lia) I)|lia].
Qed.
(* the same from the top date alone, for any m *)
Theorem date_top k m i : 7<=k -> i+5<=k -> 49<=lin3yb1_date.lU k m (k-5) -> dateOK k (S i) (lin3yb1_date.lU k m i).
Proof.
 intros K I T. pose proof (lin3yb1_date.low_top k m T i I) as L. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as F. pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate)) as P.
 split;[lia|]. exists (13*4^(k-5-i)). split;[exact (lin3xw7_ready.room k i K I)|lia].
Qed.
(* the slots alone: what the tie words and the stack theorems use of lin3ex6u_y01h_orbit.rowSizes *)
Definition rowSlots (q2:nat) (qf:nat->nat) : Prop := q2<=3 /\ forall j,qf j<=3.
Theorem slots_of ka h2x q2 c Hf qf : lin3ex6u_y01h_orbit.rowSizes ka h2x q2 c Hf qf -> rowSlots q2 qf.
Proof. intros (A & B & _). exact (conj A B). Qed.
Theorem line_slots k m : rowSlots (lin3yb1_date.s2 k m) (lin3yb1_date.sf k m).
Proof. split;[|intro j];(unfold lin3yb1_date.s2,lin3yb1_date.sf,lin3yb1_date.sl;match goal with |- ?a mod 4<=3 => pose proof (Nat.mod_upper_bound a 4 ltac:(discriminate)) end;lia). Qed.
