From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e525_bridge lin3e525_relay lin3e540_touch lin3e583_pass lin3e614_run lin3e525_depth lin3e548_count lin3e549_bounds lin3e550_first lin3e595_calls lin3e617_lift lin3e617_path lin3e634_pass lin3e634_lift lin3e634_root lin3e555_age lin3e514_deficit lin3e578_head.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma flat_prefix n Fb R Q q p z s c :
 roomAt n (Q+q) ->
 routeActions (upperP (level n)) (atDate (level n)) Q q false p z false p s ->
 freeAt n Fb R Q z c ->
 exists dst,c -[tm]->* dst /\ freeAt n Fb R (Q+q) s dst.
Proof.
 intros B T H. destruct q as [|q].
 - destruct T as (_ & _ & ->). rewrite Nat.add_0_r. exists c. exact (conj (evstep_refl _ _) H).
 - destruct (run_flat _ _ _ _ _ _ _ _ _ _ _ B T H) as (dst & P & F).
   exists dst. exact (conj (progress_evstep _ _ _ P) F).
Qed.
Theorem expose_marker n Fb R ds C g j t c x P y u v :
 let k:=level n in
 7<=k -> firstPrice k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 marked C (g j) t P y u v ->
 let h:=clockAt ds (S j)-1 in let Q:=callDate h in
 exists dst z w,c -[tm]->* dst /\ freeAt n Fb R Q z dst /\ rootCall k h z /\
 marked (upperP k) (atDate k Q) z P y u w /\
 callers ds (upstairs k) (ageBase k) (List.tl w) C g (S j) v.
Proof.
 intros k K X L (s & B & T & H) D U.
 destruct (marker_lift _ _ _ _ _ _ _ _ T P y u v D U)
   as (h & w & A & (q & a & Eq & Path & Step) & Y).
 assert (F:clockAt ds j+q<=x) by lia.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X F B Path) as (z & Run & Call & E).
 rewrite Eq in Call. rewrite <-E in Step.
 pose proof (regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as J.
 destruct (marker_root _ _ _ _ _ _ _ K Call J Step) as (b & V & Z0).
 pose proof (proj2 (ceiling_count n _ (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K) J)) as Room.
 assert (W:callDate (clockAt ds j)+4*q=callDate h) by (unfold callDate;lia).
 destruct (flat_prefix n Fb R (callDate (clockAt ds j)) (4*q) 0 s z c
    (earlier_room n (callDate (clockAt ds j)+4*q) (S (callDate h)) ltac:(rewrite W;lia) Room) Run H) as (dst & Path0 & S0).
 cbv zeta. exists dst,z,b. split;[exact Path0|].
 replace (clockAt ds (S j)-1) with h by lia.
 rewrite Z0. rewrite W in S0. exact (conj S0 (conj Call (conj V Y))).
Qed.
