From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e197_guard.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e476_step lin3e606_gate lin3e93_sweep lin3e84_seq lin3e606_map lin3e573_guard lin3e358_entry lin3e472_entry lin3e472_return lin3e91_sweep lin3e91_chain lin3e111_conv.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition foldChange (bare:bool) q :=
 ((if bare then -6 else p4 (S q)-1)-4*Z.of_nat q)%Z.
Definition entryGap m bare q total I :=
 (Z.of_nat total+I+foldChange bare q+minGap m-thrD m)%Z.
Definition stampedGap m (bare:bool) q t :=
 ((if bare then t-4*Z.of_nat q-6 else 7+t)+minGap m-thrD m)%Z.
Theorem sweep_amount m bare u t src :
 3<=m -> c0 -[tm]->+ src -> stamped m bare u t src ->
 nextHeight (level m)+3<=reserve_at bare u ->
 exists gd dst,src -[tm]->+ dst /\
 Z.of_nat gd=stampedGap m bare u t /\ LevelInv m bare u gd (nextMark bare t (tAS m)) dst.
Proof.
 intros N B Gate. revert B. destruct Gate as [q c R F A|q c r I W G n R O Q C Cost F Rep0]; intros B L.
 - destruct (enter_regular m q c (3*p4 (reserve_at false q)) (nonnegative_scale _) F A)
     as (gd & Run & E & Room).
   exists gd. eexists. split;[exact Run|].
   split;[unfold stampedGap,aO in *;rewrite N2Z.inj_add in E;change (Z.of_N (4+3*1)) with 7%Z in E;lia|].
   exact (conj N (conj (progress_trans _ _ _ _ B Run) (conj R (conj Room
      (conj eq_refl (conj L (marker_residue m c gd E))))))).
 - destruct (bare_fit _ _ _ _ _ Q C F) as (J & Eq & H & P).
   injection Eq as J0. subst J.
   destruct (freeze_return m q I W G n Q H Rep0) as (a & D & Run).
   rewrite (spare _ Q) in P. pose proof (p4_pos (q-17)).
   destruct (frozen_entry m a q (3*p4 (q-17)) O ltac:(lia) ltac:(lia)) as (gd & X & E & Room).
   pose proof (progress_trans _ _ _ _ Run X) as T.
   exists gd. eexists. split;[exact T|].
   split;[unfold stampedGap;lia|].
   exact (conj N (conj (progress_trans _ _ _ _ B T) (conj R (conj Room
      (conj eq_refl (conj L (frozen_residue m q _ a gd D E))))))).
Qed.
