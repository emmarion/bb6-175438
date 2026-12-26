(* lin3xe1_wire: CrossFour through the pass route of the uncapped line checker, so over ANY root the pass route knows (ordinary, lean, EMPTY).
   The four-turn stop is a root-free pass (lin3x07_cross.pass_fourF) and its meter is the short one plus 1 (size_four), so lin3ex6u_level.line_pass takes it.
   The level is a variable everywhere.  INDEX = level - 4 is the first argument of lineT / lineX. *)
From Coq Require Import List Arith Lia ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_base.
From L3 Require lin3e395_band lin3h92_meter lin3h94_tail lin3h05_origin lin3v20_lfour lin3v20_room lin3x07_short lin3x07_site lin3x07_cross lin3x32_frame lin3v05_end lin3i22_rear lin3f27_link lin3w48_c_y01g_num lin3ex6u_fast lin3ex6u_level.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Lemma turns_step3 n : 9<=level n -> level n mod 4=1 ->
 let kk:=lin3h05_origin.pairsO true (lastTurnL (level n)) in
 lin3h94_tail.turnsLeftO true (S n) (S (S kk))=S (lin3h94_tail.turnsLeftO true (S n) (S (S (S kk)))).
Proof.
 intros K Irr kk. destruct (lin3v20_room.stop_room n Irr K) as (_ & Lc & _ & Rm & _). fold kk in Rm. revert Rm. generalize kk. clear kk. intros h Rm.
 destruct (lin3h94_tail.turns_specO true (S n) (S (S h)) ltac:(lia)) as (_ & E1).
 destruct (lin3h94_tail.turns_specO true (S n) (S (S (S h))) ltac:(lia)) as (_ & E2).
 rewrite Lc in E1,E2. lia.
Qed.
Theorem size_four n : 9<=level n -> level n mod 4=1 -> lin3v20_lfour.qeFour n=S (lin3x07_short.qeShort n).
Proof.
 intros K Irr. pose proof (turns_step3 n K Irr) as E. cbv zeta in E.
 unfold lin3v20_lfour.qeFour,lin3x07_short.qeShort,lin3v20_lfour.fourT,lin3v20_lfour.fourH. rewrite E. clear E. ring.
Qed.
(* the same line level with the stop's name replaced by one of the pass route (slot 0); every other field is kept *)
Definition asPass (r:LineLevel) : LineLevel := {| lR:=lR r; lS:=CrossOne; lM:=lM r; lT:=lT r; lQ:=lQ r; lU:=lU r; lCut:=lCut r |}.
Definition fourPassT (N:nat) (r:LineLevel) : bool := lin3w48_c_y01g_num.fourT (level N) (lQ r) &&& lin3ex6u_level.baseT N (asPass r).
Definition fourPassF (N:nat) (r:LineLevel) : bool := lin3w48_c_y01g_num.fourT (level N) (lQ r) &&& lin3ex6u_level.baseF N (asPass r).
Section Tables.
Variables (N:nat) (r:LineLevel) (src dst0:Q*tape).
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (N-1) (N-4) dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst).
Theorem line_four_pass : fourPassT N r=true -> Goal.
Proof.
 intro H. unfold fourPassT in H. apply lazy_and in H. destruct H as (B & T).
 destruct (lin3ex6u_level.facts_n N (asPass r) T) as (Tu & K9 & K41). cbn [asPass lQ] in Tu.
 assert (K7:7<=level N) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9).
 pose proof B as F. unfold lin3w48_c_y01g_num.fourT in F. repeat rewrite lazy_and in F.
 pose proof (lin3w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
 refine (lin3ex6u_level.line_pass N (asPass r) src dst0 Start Run En _ _ T ltac:(discriminate) ltac:(discriminate)
  (lin3x07_cross.pass_fourF _ K41 K9 Ga (lin3w48_c_y01g_num.four_ok _ _ K7 Tu B)) _).
 rewrite (size_four _ K9 K41). clear. lia.
Qed.
End Tables.
(* the checker: lineT with one more branch, CrossFour over a root that is not ordinary *)
Definition lineX (N:nat) (r:LineLevel) : bool :=
 match lS r,lR r with CrossFour,Lean | CrossFour,Empty => fourPassT N r | _,_ => lin3ex6u_level.lineT N r end.
Definition lineXF (N:nat) (r:LineLevel) : bool :=
 match lS r,lR r with CrossFour,Lean | CrossFour,Empty => fourPassF N r | _,_ => lin3ex6u_level.lineF N r end.
Theorem lineX_eq N r : lineXF N r=lineX N r.
Proof.
 assert (E:fourPassF N r=fourPassT N r).
 { unfold fourPassF,fourPassT,lin3ex6u_level.baseF,lin3ex6u_level.baseT,lin3ex6u_fast.tableF,tableT. rewrite lin3ex6u_fast.rows_l. reflexivity. }
 unfold lineXF,lineX. rewrite E,lin3ex6u_level.line_eq. reflexivity.
Qed.
Theorem lineX_keep N r : lin3ex6u_level.lineT N r=true -> lineX N r=true.
Proof.
 intro H. pose proof (lin3ex6u_level.line_base N r H) as St. unfold lin3ex6u_level.baseT in St. repeat rewrite lazy_and in St. destruct St as ((((St & _) & _) & _) & _). unfold lineX. unfold stepT in St.
 destruct (lS r);try exact H. destruct (lR r);[exact H|discriminate St|discriminate St].
Qed.
Theorem lineX_level N r (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> lineX N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. unfold lineX in H.
 destruct (lS r);try exact (lin3ex6u_level.line_level N r src dst0 Start Run En H).
 destruct (lR r);[exact (lin3ex6u_level.line_level N r src dst0 Start Run En H)|exact (line_four_pass N r src dst0 Start Run En H)|exact (line_four_pass N r src dst0 Start Run En H)].
Qed.
