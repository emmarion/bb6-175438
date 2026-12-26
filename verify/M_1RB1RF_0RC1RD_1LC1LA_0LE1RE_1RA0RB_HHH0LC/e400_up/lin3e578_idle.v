From L3 Require lin3e223_place lin3e255_tick lin3e257_forget lin3e257_measured lin3e525_tick lin3e540_touch lin3e544_head lin3e544_move lin3e546_cut lin3e546_gate lin3e551_path lin3e551_read lin3e551_stamp lin3e558_action lin3e558_idle lin3e558_quiet lin3e577_path.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_forget lin3e255_tick lin3e257_measured lin3e546_gate lin3e546_cut lin3e223_place lin3e544_head lin3e540_touch lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e551_stamp lin3e551_path lin3e544_head.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e257_forget lin3e558_quiet lin3e558_idle lin3e558_action lin3e544_move lin3e551_stamp lin3e577_path.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque atR moveR lin3e504_hist.due lin3e505_pay.exitPay lin3e257_div.token lastPaid.
Local Open Scope nat_scope.
Lemma idle_head ka Q z :
 6<=ka -> rootShape ka Q z -> rootLimit ka Q -> Q mod 4<>3 -> rootStock ka z ->
 exists w, Rise (upperP ka) (atDate ka Q) z w /\ rootStock ka w /\ tl w=tl z.
Proof.
 intros K R L N H.
 pose proof R as (rs & G & a & f & t & Y & _). subst z.
 pose proof (proj1 (proj2 (read_root _ _ _ _ _ _ _ R))) as P.
 destruct (proj2 (exact_payments _ _ _ _ _ _ _ K R) L) as [B F].
 apply (quiet_rise (root ka 0 0 0) (atDate ka Q) rs G a f t).
 - rewrite visible_row,P. exact N.
 - exact H.
 - exact (conj (B 0 0 0) F).
Qed.
Local Transparent atR.
Lemma after_move d q s : atR d q (moveR d s)=atR d (S q) s.
Proof. induction q as [|q IH];[reflexivity|exact (f_equal (moveR d) IH)]. Qed.
Lemma idle_path k Q q z :
 6<=k -> rootShape k Q z -> rootLimit k (Q+q) -> Q mod 4+q<=3 -> rootStock k z ->
 exists w, tl w=tl z /\ rootShape k (Q+q) w /\
   sight k (Q+q) w=atR (lowD k 3) q (sight k Q z) /\
   forall b e,wideActions (upperP k) (atDate k) Q q b e z b e w.
Proof.
 intros K. revert Q z. induction q as [|q IH];intros Q z A L M H.
 - exists z. rewrite Nat.add_0_r. split;[reflexivity|]. split;[exact A|].
   split;[reflexivity|]. intros. repeat split.
 - destruct (idle_head _ _ _ K A (prior_limit k Q (Q+S q) K ltac:(lia) L) ltac:(lia) H)
     as (v & R & F & E).
   assert (J:S Q mod 4=Q mod 4+1).
   { symmetry. apply (Nat.mod_unique _ _ (Q/4));pose proof (Nat.div_mod Q 4 ltac:(lia));lia. }
   replace (Q+S q) with (S Q+q) in * by lia.
   destruct (IH (S Q) v (root_rise _ _ _ _ _ K eq_refl R A) L ltac:(lia) F) as (w & Y & B & P & T).
   exists w. split;[now rewrite Y|]. split;[exact B|]. split.
   + rewrite P,(sight_step _ _ _ _ K (sent_rise _ _ _ _ _ K eq_refl R A)). apply after_move.
   + intros b e. exists b,e,v. exact (conj (or_introl (onward _ _ b e _ _ R)) (T b e)).
Qed.
