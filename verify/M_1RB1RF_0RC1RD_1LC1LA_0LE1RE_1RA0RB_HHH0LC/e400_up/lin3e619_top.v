From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e514_deficit lin3e525_bridge lin3e525_depth lin3e525_relay lin3e540_touch lin3e548_count lin3e549_bounds lin3e550_first lin3e555_age lin3e578_head lin3e582_flow lin3e583_pass lin3e595_calls lin3e614_run lin3e617_lift lin3e617_path lin3e619_request lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e582_flow lin3e583_pass.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost.
Local Open Scope nat_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue lin3e230_cost.thirdGap.
From L3 Require Import lin3e617_path lin3e617_lift lin3e595_calls lin3e614_run lin3e548_count lin3e525_relay lin3e540_touch lin3e578_head lin3e549_bounds lin3e221_loop lin3e514_deficit lin3e223_place lin3e550_first lin3e555_age.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e619_request lin3e525_bridge lin3e525_depth.
Local Open Scope nat_scope.
Local Opaque firstPrice rootCall upperP atDate ageBase freeAt.
Definition waitingAt n Fb R ds C g j p e v dst :=
 let k:=level n in let Q:=callDate (clockAt ds (S j)-1) in
 exists s w,freeAt n Fb R Q s dst /\ rootCall k (clockAt ds (S j)-1) s /\
    routeAt (upperP k) (atDate k Q) true p s false e w /\
    callers ds (upstairs k) (ageBase k) (List.tl w) C g (S j) v.
Lemma run_prefix n Fb R Q q p z s c :
 roomAt n (Q+q) ->
 routeActions (upperP (level n)) (atDate (level n)) Q q true p z true p s ->
 freeAt n Fb R Q z c ->
 exists dst,c -[tm]->* dst /\ freeAt n Fb R (Q+q) s dst.
Proof.
 intros B T H. destruct q as [|q].
 - destruct T as (_ & _ & ->). rewrite Nat.add_0_r. exists c. exact (conj (evstep_refl _ _) H).
 - destruct (run_flat _ _ _ _ _ _ _ _ _ _ _ B T H) as (dst & P & F).
   exists dst. exact (conj (progress_evstep _ _ _ P) F).
Qed.
Theorem expose_request n Fb R ds C g j t c x p e v :
 let k:=level n in
 7<=k -> firstPrice k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 routeAt C (g j) true p t false e v ->
 exists dst,c -[tm]->* dst /\ waitingAt n Fb R ds C g j p e v dst.
Proof.
 intros k K X L (s & B & T & H) D U.
 destruct (request_lift _ _ _ _ _ _ _ _ T p e v D U)
   as (h & w & A & (q & a & Eq & Path & Step) & Y).
 assert (F:clockAt ds j+q<=x) by lia.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X F B Path) as (z & Run & Call & E).
 rewrite Eq in Call. rewrite <-E in Step.
 pose proof (regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as J.
 destruct (regular_accept _ _ _ _ _ _ _ _ K Call J Step) as (b & V & _ & Z0 & _).
 pose proof (proj2 (ceiling_count n _ (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K) J)) as Room.
 assert (W:callDate (clockAt ds j)+4*q=callDate h) by (unfold callDate;lia).
 destruct (run_prefix n Fb R (callDate (clockAt ds j)) (4*q) p s z c
    (earlier_room n (callDate (clockAt ds j)+4*q) (S (callDate h)) ltac:(rewrite W;lia) Room) Run H) as (dst & P & S0).
 exists dst. split;[exact P|]. unfold waitingAt.
 replace (clockAt ds (S j)-1) with h by lia.
 exists z,b. rewrite Z0. rewrite W in S0. exact (conj S0 (conj Call (conj V Y))).
Qed.
