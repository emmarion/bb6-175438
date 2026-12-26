(* lin3xy9_clock, by hand (stage lin3xy9): ONE DATE PREMISE IN PLACE OF 8*ka+400 <= h, 2*(8k+64+8i) <= u AND THE AGE, TRUE FOR EVERY ROW OF THE LINE.
   readyAt k i u : some s with 8k+64+8i <= 8*2^i*s, 2s <= u, 3 <= u (the premises of lin3xw7_clock.lean_fast).
   ready_old  : the old premise gives it.   ready_big : 8*k+400 <= h gives it at thirdDate h + q (lin3xy1_cone.Bg).   ready_up : a later date keeps it.
   ready_lean : it gives the four facts of lin3i43_lean.lean_any.   ready_age : it gives lin3ex6u_y01h_orbit.age_all's conclusion.
   line_ready : every row i + 5 <= k of the line has it at its own date, untied or tied, low or not (from the top date alone; top_line for m = rootM k).
   No level, no step bound. *)
From L3 Require lin3xw7_clock lin3xw7_ready lin3e579_speed lin3e565_seed lin3yb1_date lin3yb1_own lin3xy9_top lin3e38_lvl lin3e39_inst lin3e725_tag lin3e318_three lin3f56_lean lin3f27_link lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
Local Open Scope nat_scope.
Local Notation lU := lin3yb1_date.lU.
Definition readyAt (k i u:nat) : Prop := exists s,8*k+64+8*i<=8*2^i*s /\ 2*s<=u /\ 3<=u.
Lemma two_pos i : 1<=2^i. Proof. pose proof (Nat.pow_nonzero 2 i ltac:(discriminate)). lia. Qed.
Theorem ready_old k i u : 2*(8*k+64+8*i)<=u -> readyAt k i u.
Proof. intro H. exists (8*k+64+8*i). pose proof (two_pos i) as T. split;[nia|]. lia. Qed.
Theorem ready_big k i h q : i<=k -> 8*k+400<=h -> readyAt k i (lin3e565_seed.thirdDate h+q).
Proof. intros I H. apply ready_old. unfold lin3e565_seed.thirdDate. lia. Qed.
Theorem ready_up k i u v : u<=v -> readyAt k i u -> readyAt k i v.
Proof. intros H (s & A & B & C). exists s. lia. Qed.
Theorem ready_lean d r k i u : 7<=k -> i<=k -> lin3e41_tow.dP d=lin3e38_lvl.PL k (S i) -> lin3e41_tow.dlam d=lin3e39_inst.lamT i -> lin3e41_tow.dkap d=lin3e39_inst.kapT k i ->
 lin3e725_tag.plainRow d r -> lin3e318_three.rapid d -> readyAt k i u ->
 lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u.
Proof. intros K I P L Kp A R (s & X & Y & Z). exact (lin3xw7_clock.lean_fast d r k i u s K I P L Kp A R X Y Z). Qed.
Theorem ready_age k i u a : a<=4*k+20 -> readyAt k i u -> S a<=lin3e579_speed.speed i*(u-u/2).
Proof.
 intros A (s & X & Y & _). unfold lin3e579_speed.speed. assert (S1:s<=u-u/2) by (pose proof (Nat.mul_div_le u 2);lia).
 apply (Nat.mul_le_mono_l _ _ (8*2^i)) in S1. lia.
Qed.
Lemma Fl_four e : 52*4^e<=lin3yb1_date.Fl e+3.
Proof. induction e as [|e IH];[cbn;lia|]. cbn [lin3yb1_date.Fl]. rewrite Nat.pow_succ_r'. lia. Qed.
Theorem line_ready k m i : 7<=k -> i+5<=k -> 49<=lU k m (k-5) -> readyAt k (S i) (lU k m i).
Proof.
 intros K I T. pose proof (lin3yb1_date.low_top k m T i I) as L. pose proof (Fl_four (k-5-i)) as F. exists (13*4^(k-5-i)).
 assert (P:1<=4^(k-5-i)) by (pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate));lia).
 split;[exact (lin3xw7_ready.room k i K I)|]. lia.
Qed.
Theorem line_ready_root k i : 9<=k -> i+5<=k -> readyAt k (S i) (lU k (lin3yb1_own.rootM k) i).
Proof. intros K I. apply line_ready;[lia|exact I|]. destruct (lin3xy9_top.top_line k K) as (_ & _ & _ & _ & E & _). rewrite E. apply le_n. Qed.
