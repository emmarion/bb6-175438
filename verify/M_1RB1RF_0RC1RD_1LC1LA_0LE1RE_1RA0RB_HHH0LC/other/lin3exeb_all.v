From BusyCoq Require BB62 TM.
From L3 Require lin3ex1_levels lin3exe_all lin3exe_occ lin3exeb_level lin3i22_rear lin3v05_end lin3x32_frame.
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3ex6u_base.
Local Open Scope nat_scope.
Definition lineW (N:nat) (r:LineLevel) : bool := (lin3exe_all.lineV N r || lin3exeb_level.liftAll N r)%bool.
Theorem levelW N r (src dst0:Q*tape) : lineW N r=true -> c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt N (N-2) false (lin3v05_end.Wk (S N) (N-2)) dst.
Proof.
 intros T Start Run En. unfold lineW in T. apply Bool.orb_true_iff in T. destruct T as [T|T];
 [exact (lin3exe_all.levelV N r src dst0 T Start Run En)|exact (lin3exeb_level.lift_all_level N r src dst0 Start Run En T)].
Qed.
Theorem levelW_step k r : 9<=k -> k mod 4=1 -> lineW (k-4) r=true -> lin3ex1_levels.stepAt k.
Proof.
 intros K M T. destruct (lin3ex1_levels.shift k K) as (j & ->). unfold lin3ex1_levels.stepAt. rewrite M. intros c d Start Run En.
 destruct (levelW (5+j) r c d T Start Run En) as (dst & R & N). exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|exact N].
Qed.
