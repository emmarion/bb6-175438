From L3 Require lin3e223_place lin3e255_tick lin3e34_tr lin3e514_deficit lin3e525_tick lin3e540_touch lin3e544_head lin3e544_write lin3e546_cut lin3e546_gate lin3e549_bounds lin3e550_first lin3e551_call lin3e551_gap lin3e551_path lin3e551_read lin3e551_stamp lin3e555_age lin3e556_head lin3e558_idle lin3e558_pass lin3e558_root lin3e578_gap lin3e578_head lin3e578_idle lin3e582_flow lin3e583_call lin3e583_pass lin3e595_mass.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_tick lin3e546_gate lin3e546_cut lin3e223_place lin3e549_bounds lin3e544_head lin3e544_write lin3e540_touch lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e551_stamp lin3e551_path lin3e551_gap lin3e551_call lin3e550_first lin3e544_head lin3e514_deficit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K onCall.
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
From L3 Require Import lin3e34_tr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue ageValue.
From L3 Require Import lin3e556_head lin3e558_idle.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent onCall.
From L3 Require Import lin3e558_pass lin3e558_root lin3e544_write lin3e551_stamp.
Local Open Scope nat_scope.
Local Opaque lin3e257_forget.atR lin3e257_forget.moveR lin3e504_hist.due lin3e505_pay.exitPay lin3e257_div.token lastPaid.
From L3 Require Import lin3e578_head lin3e578_idle lin3e578_gap lin3e582_flow lin3e583_pass lin3e583_call.
Local Open Scope nat_scope.
Local Transparent lin3e549_normal.regularPrice lin3e530_ledger.inputAt.
From L3 Require Import lin3e595_mass.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma regular_limit k x q :
 7<=k -> firstPrice k x -> q<=callDate x -> rootLimit k q.
Proof.
 intros K X H. exact (prior_limit k q (callDate (beyond x)) ltac:(lia)
   ltac:(unfold callDate,beyond in *;lia) (proj2 (proj2 (second_before_root k x ltac:(lia) X)))).
Qed.
Theorem regular_accept ka u a p z b e w :
 7<=ka -> rootCall ka u z -> rootLimit ka (callDate u) ->
 routeAt (upstairs ka) (ageBase ka u) a p (tl z) b e w ->
 exists v, routeAt (upperP ka) (atDate ka (callDate u)) a p z b e v /\ rootStock ka v /\ tl v=w /\
    rootShape ka (S (callDate u)) v /\ sent ka (callDate u) z v.
Proof.
 intros K0 T L V. assert (K:6<=ka) by lia.
 pose proof (regular_call_gate _ _ _ K0 T L) as A.
 unfold rootGate in A. rewrite <-(proj1 (call_fields _ _ _ T)) in A.
 rewrite <-(regular_amount _ _ _ K T L) in V.
 pose proof (proj1 T) as R.
 pose proof R as (rs & G & a0 & f & t & Y & _). subst z.
 rewrite visible_row in A. destruct a0 as [g|],f as [gf|];try contradiction.
 destruct A as (E & B & i & h & k & Pay). subst G.
 pose proof (proj1 (root_exit _ _ _ _ _ _ _ K R)) as H.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as (M & F).
 rewrite <-H in Pay.
 unfold onCall,sight in V. rewrite visible_row in V.
 exists (lvOf (upperP ka) (afterCarry (upperP ka) (atDate ka (callDate u)) rs g)::w).
 split.
 - refine (transfer_route (root ka i h k) (atDate ka (callDate u)) rs g gf a p t b e w
     (conj (M i h k) (conj F (eq_trans H (root_out ka (callDate u) i h k (length rs))))) B (prior_pay _ _ _ _ Pay) _).
   change (routeAt (upstairs ka)
    (further (upperP ka) (lastPaid (upperP ka) (atDate ka (callDate u)) rs) g gf) a p t b e w).
   rewrite H. exact V.
 - split;[exact (carry_stock _ _ _ _ _ w Pay)|]. split;[reflexivity|]. split.
   + exact (write_drop ka (callDate u) rs _ g (Some gf) t _ 0%N w K R (proj2 (budget_solid _ _ _ (M i h k)))).
   + exact (sent_full _ _ _ _ _ _ _ _ K R (proj1 (proj2 (proj1 Pay)))).
Qed.
Theorem regular_call k u x a p z b e w :
 7<=k -> firstPrice k x -> u<x -> rootCall k u z ->
 routeAt (upstairs k) (ageBase k u) a p (tl z) b e w ->
 exists y,routeActions (upperP k) (atDate k) (callDate u) 4 a p z b e y /\
   rootCall k (S u) y /\ tl y=w.
Proof.
 intros K X U T V. assert (K0:6<=k) by lia.
 destruct (regular_accept _ _ _ _ _ _ _ _ K T
    (regular_limit k x (callDate u) K X ltac:(unfold callDate;lia)) V) as (v & A & B & E & R & D).
 pose proof (gap_call _ _ _ _ K0 T D) as G.
 assert (J:S (callDate u) mod 4=0).
 { symmetry. apply (Nat.mod_unique _ _ (3+u));unfold callDate;lia. }
 destruct (idle_path k (S (callDate u)) 3 v K0 R
    (regular_limit k x (S (callDate u)+3) K X ltac:(unfold callDate;lia)) ltac:(lia) B) as (y & H & C & Y & L).
 exists y. split;[exists b,e,v;exact (conj A (route_prior _ _ _ _ _ _ _ _ _ _ (L b e)))|].
 split;[|exact (eq_trans H E)].
 replace (S (callDate u)+3) with (callDate (S u)) in C,Y by (unfold callDate;lia).
 replace (S (callDate u)) with (launch (S u)) in Y by (unfold callDate,launch;lia).
 split;[exact C|]. exists v. exact (conj G Y).
Qed.
Theorem regular_calls k u q x a p z b e w :
 7<=k -> firstPrice k x -> u+q<=x -> rootCall k u z ->
 routeActions (upstairs k) (ageBase k) u q a p (tl z) b e w ->
 exists y,routeActions (upperP k) (atDate k) (callDate u) (4*q) a p z b e y /\
   rootCall k (u+q) y /\ tl y=w.
Proof.
 intros K X. revert u a p z. induction q as [|q IH];intros u a p z U T V.
 - destruct V as (-> & -> & <-). rewrite Nat.add_0_r. exists z.
   split;[repeat split|exact (conj T eq_refl)].
 - destruct V as (g & h & v & A & F).
   destruct (regular_call k u x _ _ _ _ _ _ K X ltac:(lia) T A) as (s & W & D & E).
   rewrite <-E in F.
   destruct (IH (S u) g h s ltac:(lia) D F) as (y & B & C & J).
   exists y. replace (u+S q) with (S u+q) by lia. split;[|exact (conj C J)].
   replace (4*S q) with (4+4*q) by lia.
   apply (route_join _ _ _ 4 (4*q) _ _ _ g h s _ _ _ W).
   replace (callDate u+4) with (callDate (S u)) by (unfold callDate;lia). exact B.
Qed.
