From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e634_expose lin3e221_loop lin3e525_depth lin3e548_count lin3e549_bounds lin3e550_first lin3e595_calls lin3e617_lift lin3e617_path lin3e636_base lin3e623_detail lin3e636_ports lin3e674_root lin3e674_lift lin3e672_lean lin3e673_free lin3e626_clock lin3e629_resume.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem walk_call n Fb R ds C g j t c x v Tail :
 let k:=level n in
 7<=k -> firstPrice k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 walks C (g j) t R v Tail ->
 exists last,c -[tm]->+ last /\ lin3e617_lift.pending n Fb Tail ds C g (S j) v last.
Proof.
 intros k K X L (s & B & T & H) D U.
 destruct (walking_lift _ _ _ _ _ _ _ _ T R v Tail D U)
   as (h & w & A & (q & a & Eq & Path & Step) & Y).
 assert (F:clockAt ds j+q<=x) by lia.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X F B Path) as (z & Run & Call & E).
 rewrite Eq in Call. rewrite <-E in Step.
 pose proof (regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as J.
 destruct (walk_root _ _ _ _ _ _ K Call J Step) as (b & V & Z0 & Rest).
 pose proof (proj2 (ceiling_count n _ (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K) J)) as Room.
 assert (W:callDate (clockAt ds j)+4*q=callDate h) by (unfold callDate;lia).
 destruct (flat_prefix n Fb R (callDate (clockAt ds j)) (4*q) 0 s z c
    (earlier_room n (callDate (clockAt ds j)+4*q) (S (callDate h)) ltac:(rewrite W;lia) Room) Run H) as (dst & Path0 & S0).
 rewrite W in S0. rewrite <-Z0 in Y.
 destruct (free_walk _ _ _ _ _ _ _ _ (earlier_room n (callDate h) (S (callDate h)) ltac:(lia) Room) S0 V)
   as (mid & Move & End).
 rewrite A in Rest.
 assert (Date:S (callDate h)=afterDate ds j) by (unfold afterDate;replace (clockAt ds (S j)-1) with h by lia;reflexivity).
 rewrite Date in End.
 destruct (lin3e629_resume.resume_root n Fb Tail ds C g j v x b mid K X L Rest Y End)
   as (last & Back & Out).
 exists last. exact (conj (evstep_progress_trans _ _ _ _ Path0 (progress_trans _ _ _ _ Move Back)) Out).
Qed.
Definition walkingVisits P (g:nat->Z) m (A:visitState) :=
 forall R j t c v Tail,S j<=m -> A R j t c -> walks P (g j) t R v Tail ->
 exists dst,c -[tm]->+ dst /\ A Tail (S j) v dst.
Theorem walking_clock n D P g m x :
 let k:=level n in
 7<=k -> firstPrice k x -> clockAt D m<=x -> due D m ->
 walkingVisits P g m (clockState n D P g).
Proof.
 intros k K X L B R j t c v Tail F H W.
 exact (walk_call _ _ _ _ _ _ _ _ _ _ _ _ K X
    (Nat.le_trans _ _ _ (earlier_clock _ _ _ F) L) H (paid_prefix D _ m F B) W).
Qed.
