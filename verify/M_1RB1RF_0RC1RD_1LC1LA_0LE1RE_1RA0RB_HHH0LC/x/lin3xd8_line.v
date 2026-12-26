From BusyCoq Require BB62 TM.
From L3 Require lin3x91_level lin3ex6u_level lin3ex6u_base lin3x43_level lin3x75_level lin3xb4_level lin3xb7_level lin3xd0_level lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3w48_c_y01h_level.
Local Open Scope nat_scope.
(* lin3xd8_line: ONE checker for every line level with a proved branch.  Index N = level - 4 (the premise is lineEntry (N-1) (N-4)); every branch tests at the LEVEL VALUE level N itself.
   Branches: lin3x91_level.lineT (level at most 166), lin3ex6u_level.lineT (no cap), lin3x43_level.liftLine (lift, any root residue), lin3xb4_level.liftZero (lift, marker 0 gone),
   lin3x75_level.lineOneT (CrossOne up to 5), lin3xb7_level.crossLine (occupied root, contact 17/4..21/4, row two crossed), lin3xd0_level.shortLineT (occupied root, contact 6..13/2).
   The linear-time twins are evaluated; only a case split into the branches' theorems. *)
Definition rootU (o:rootKind) : lin3ex6u_base.rootKind := match o with Ordinary => lin3ex6u_base.Ordinary | Lean => lin3ex6u_base.Lean | Empty => lin3ex6u_base.Empty end.
Definition stopU (s:stopKind) : lin3ex6u_base.stopKind := match s with
 | CrossOne => lin3ex6u_base.CrossOne | CrossTwo => lin3ex6u_base.CrossTwo | CrossFour => lin3ex6u_base.CrossFour | MergeShort => lin3ex6u_base.MergeShort
 | MergeFull => lin3ex6u_base.MergeFull | MergeLift => lin3ex6u_base.MergeLift | CrossThree => lin3ex6u_base.CrossThree | OtherPass => lin3ex6u_base.OtherPass end.
Definition toU (r:LineLevel) : lin3ex6u_base.LineLevel := lin3ex6u_base.Build_LineLevel (rootU (lR r)) (stopU (lS r)) (lM r) (lT r) (lQ r) (lU r) (lCut r).
Definition allL (N:nat) (r:LineLevel) : bool :=
 if lin3x91_level.lineF N r then true else if lin3ex6u_level.lineF N (toU r) then true else if lin3x43_level.liftF N r then true else if lin3xb4_level.liftZeroF N r then true
 else if lin3x75_level.lineOneT N r then true else if lin3xb7_level.crossLineF N r then true else lin3xd0_level.shortLineF N r.
Theorem all_levelL N r (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> allL N r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. unfold allL in H.
 destruct (lin3x91_level.lineF N r) eqn:E1;[rewrite lin3x91_level.line_eq in E1;exact (lin3x91_level.line_level N r src dst0 Start Run En E1)|].
 destruct (lin3ex6u_level.lineF N (toU r)) eqn:E2;[rewrite lin3ex6u_level.line_eq in E2;exact (lin3ex6u_level.line_level N (toU r) src dst0 Start Run En E2)|].
 destruct (lin3x43_level.liftF N r) eqn:E3;[rewrite lin3x43_level.lift_eq in E3;exact (lin3x43_level.lift_level N r src dst0 Start Run En E3)|].
 destruct (lin3xb4_level.liftZeroF N r) eqn:E4;[rewrite lin3xb4_level.zero_eq in E4;exact (lin3xb4_level.zero_level N r src dst0 Start Run En E4)|].
 destruct (lin3x75_level.lineOneT N r) eqn:E5;[exact (lin3x75_level.line_level_one N r src dst0 Start Run En E5)|].
 destruct (lin3xb7_level.crossLineF N r) eqn:E6;[rewrite lin3xb7_level.cross_eq in E6;exact (lin3xb7_level.cross_level N r src dst0 Start Run En E6)|].
 rewrite lin3xd0_level.short_eq in H. exact (lin3xd0_level.short_level N r src dst0 H Start Run En).
Qed.
