From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e476_step lin3e514_deficit lin3e540_touch lin3e546_cut lin3e546_gate lin3e548_count lin3e549_bounds lin3e550_first lin3e555_age lin3e559_entry lin3e559_prefix lin3e571_last lin3e578_head lin3e578_move lin3e582_flow lin3e583_chain lin3e583_pass lin3e583_start lin3e595_calls lin3e91_chain lin3i14_e540_touch lin3i14_e559_entry lin3i14_e578_start lin3i14_e582_visit lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e546_gate lin3e546_cut lin3e223_place lin3e549_bounds lin3e548_count lin3e540_touch lin3i14_e540_touch.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first lin3e514_deficit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e551_call.onCall.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e476_step.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue ageValue.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e91_chain lin3e221_loop lin3e559_prefix lin3e559_entry lin3i14_e559_entry lin3e571_last lin3e578_move lin3e578_head lin3i14_e578_start lin3e582_flow lin3i14_e582_visit lin3e583_pass lin3e583_chain lin3e583_start lin3e595_calls.
Local Open Scope nat_scope.
Theorem regular_run n Fb i Q q a p z b e w c src :
 let k:=level n in 7<=k -> 0<Q -> rootLimit k (Q+q) -> e+3<=i ->
 routeActions (upperP k) (atDate k) Q q a p z b e w ->
 src -[tm]->+ c -> stage n Fb i Q a p z c ->
 exists dst,src -[tm]->+ dst /\ stage n Fb i (Q+q) b e w dst.
Proof.
 revert Q a p z c. induction q as [|q IH];intros Q a p z c k K H L Cap A J Y.
 - destruct A as (-> & -> & ->). rewrite Nat.add_0_r. exists c. auto.
 - destruct A as (g & h & t & V & F).
   assert (M:h<=e) by exact (route_steps _ _ _ _ _ _ _ _ _ _ F).
   assert (R:roomAt n Q).
   { destruct Q as [|u];[lia|].
     exact (proj2 (ceiling_count n u ltac:(fold k;lia)
        (prior_limit k u (S u+S q) ltac:(lia) ltac:(lia) L))). }
   destruct (proj2 (route_visit n Fb i Q a p z g h t c ltac:(lia) R ltac:(lia) V Y)) as (s & D & E).
   replace (Q+S q) with (S Q+q) in L |- * by lia.
   exact (IH (S Q) g h t s K ltac:(lia) L Cap F (progress_trans _ _ _ _ J D) E).
Qed.
Lemma regular_route n i src j x h b e w :
 let k:=level n in 7<=k -> firstPrice k x -> atHandoff n i src j ->
 h<=x -> e+3<=i ->
 routeActions (upstairs k) (ageBase k) 0 h false (jump_at k) (firstAbove k j) b e w ->
 wideStage n i src h b e 0 w.
Proof.
 intros k K X (_ & _ & O & z & T & E & c & P & S0) H Cap V.
 fold k in E,O,T,S0. rewrite <-E in V.
 pose proof (from_schedule k 0 j _ _ _ ltac:(lia) (proj2 (call_span _ _ _ _ _ _ O T))) as U.
 destruct (regular_calls k 0 h x _ _ _ _ _ _ K X H U V) as (s & B & F & D).
 replace (0+h) with h in F by lia.
 assert (A:callDate 0+4*h=callDate h) by (unfold callDate;lia).
 destruct (regular_run n (Fb1R (S n)) i (callDate 0) (4*h) _ _ _ _ _ _ c src K
    ltac:(unfold callDate;lia)
    (regular_limit k x (callDate 0+4*h) K X ltac:(unfold callDate;lia)) Cap B P S0) as (dst & L & Z0).
 rewrite A in Z0. exists s,dst. exact (conj F (conj D (conj L Z0))).
Qed.
Theorem regular_cover n i src j x :
 let k:=level n in 7<=k -> firstPrice k x -> atHandoff n i src j ->
 routeCovered (upstairs k) (ageBase k) i x 0 false (jump_at k) (firstAbove k j).
Proof.
 intros k K X T q p z e w H Cap A V N.
 pose proof (route_order _ _ _ _ _ _ _ _ V).
 destruct (regular_route n i src j x q true p z K X T ltac:(lia) ltac:(lia) A)
   as (y & c & B & E & D & R).
 change (List.tl y=z) in E. rewrite <-E in V.
 rewrite Nat.add_0_l in V,H.
 pose proof (regular_limit k x (callDate q) K X ltac:(unfold callDate;lia)) as L.
 destruct (regular_accept k q true p y false e w K B L V) as (v & Step & _ & J & _).
 assert (Room:roomAt n (callDate q)).
 { destruct (callDate q) as [|l] eqn:Q.
   - unfold callDate in Q. lia.
   - exact (proj2 (ceiling_count n l ltac:(fold k;lia) (prior_limit k l (S l) ltac:(lia) ltac:(lia) L))). }
 rewrite <-J in N |- *. apply price_tail;[|exact N].
 exact (proj1 (route_visit n _ i (callDate q) true p y false e v c ltac:(fold k;lia)
    Room Cap Step R) eq_refl eq_refl).
Qed.
