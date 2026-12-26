From BusyCoq Require BB62 TM.
From L3 Require lin3ex1_levels lin3ex6u_level lin3exe_level lin3exe_occ lin3exe_one lin3exe_zero lin3i22_rear lin3v05_end lin3x21_open lin3x32_frame lin3y01h_cap.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3ex6u_base.
Local Open Scope nat_scope.
Definition lineV (N:nat) (r:LineLevel) : bool :=
 (lin3ex6u_level.lineT N r || lin3exe_level.liftLine N r || lin3exe_one.lineOneT N r || lin3exe_zero.liftZero N r)%bool.
Theorem levelV N r (src dst0:Q*tape) : lineV N r=true -> c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof.
 intros T Start Run En. unfold lineV in T. repeat rewrite Bool.orb_true_iff in T. destruct T as [[[T|T]|T]|T].
 - exact (lin3ex6u_level.line_level N r src dst0 Start Run En T).
 - exact (lin3exe_level.lift_level N r src dst0 Start Run En T).
 - exact (lin3exe_one.line_level_one N r src dst0 Start Run En T).
 - exact (lin3exe_zero.zero_level N r src dst0 Start Run En T).
Qed.
Theorem levelV_step k r : 9<=k -> k mod 4=1 -> lineV (k-4) r=true -> lin3ex1_levels.stepAt k.
Proof.
 intros K M T. destruct (lin3ex1_levels.shift k K) as (j & ->). unfold lin3ex1_levels.stepAt. rewrite M. intros c d Start Run En.
 destruct (levelV (5+j) r c d T Start Run En) as (dst & R & N). exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|exact N].
Qed.
Theorem occV_step k r : 9<=k -> k mod 4=1 -> lin3exe_occ.levelT (k-4) r=true -> lin3ex1_levels.stepAt k.
Proof.
 intros K M T. destruct (lin3ex1_levels.shift k K) as (j & ->). unfold lin3ex1_levels.stepAt. rewrite M. intros c d Start Run En.
 destruct (lin3exe_occ.occupied_level (5+j) r c d Start Run En T) as (dst & R & N). exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|exact N].
Qed.
Theorem classO_iff N r : lin3exe_occ.classO N r=true <->
 5<=N /\ lin3x21_open.openTest (level N)=true /\ (Z.of_nat (level N)<=1072000000)%Z /\ level N mod 4=1 /\ (1000+4*Z.of_nat (level N)<=lin3exe_occ.oM r)%Z.
Proof. unfold lin3exe_occ.classO. repeat rewrite lin3y01h_cap.lazy_and. rewrite Nat.leb_le,Nat.eqb_eq,!Z.leb_le. tauto. Qed.
