From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e514_deficit lin3e525_bridge lin3e525_depth lin3e546_gate lin3e548_count lin3e549_bounds lin3e550_first lin3e555_age lin3e578_head lin3e595_calls lin3e614_lift lin3e615_edit lin3e615_root lin3e617_lift lin3e617_path lin3e625_resume lin3e625_root lin3e626_clock lin3e626_kind lin3e629_resume lin3e633_law lin3e633_marker lin3e91_chain lin3i14_e626_kind lin3i14_e633_law lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e514_deficit lin3e525_depth lin3e546_gate lin3e548_count lin3e549_bounds lin3e555_age lin3e578_head lin3e617_path lin3e625_resume lin3e626_clock lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e525_bridge lin3e615_edit lin3e595_calls lin3e550_first lin3e617_lift lin3e614_lift lin3b2_rle.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e633_marker lin3e633_law lin3i14_e633_law lin3e625_root lin3e615_root lin3e629_resume.
Local Open Scope nat_scope.
Local Opaque resumeAt rootCall lin3e223_place.upperP.
Lemma plan_head k u s p R m q z w :
 7<=k -> rootLimit k (callDate u) -> rootCall k u z ->
 farPlan k (callDate u) s p R m q z w -> List.tl w<>[] -> resumeAt k (S u) w.
Proof.
 intros K B H A N. destruct A as [d ds row ss e b C r A B0 q D T G J E|ds ss C x v r S0 E U].
 - exact (carried_head k u d ds row ss e K B H D T N).
 - exact (marker_head k u _ ds ss C x v K B H eq_refl U N).
Qed.
Theorem scheduled_return n D C g j t s p R m q z w c x :
 let k:=level n in let h:=clockAt D (S j) in let Q:=callDate (h-1) in let Fb:=Fb1R (S n) in
 7<=k -> firstPrice k x -> h<=x -> rootCall k (h-1) z ->
 farPlan k Q s p R m q z w ->
 callers D (upstairs k) (ageBase k) (List.tl w) C g (S j) t -> t<>[] ->
 freeAt n Fb R Q z c ->
 Q+5=4^(S (length D))*(j+4) /\
 internal (kindAfter m s) /\ (forall rho,m=Short rho -> rho<4) /\
 exists Rt v dst, suffix (kindAfter m s) (widthAfter m s p q)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\
 lin3e617_lift.pending n Fb Rt D C g (S j) (paidRows v t) dst.
Proof.
 intros k h Q Fb K X L H A J N F.
 pose proof (regular_limit k x Q K X ltac:(unfold Q,callDate;lia)) as B.
 pose proof (proj2 (ceiling_count n Q (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K) B)) as Cap.
 destruct (far_contact _ _ _ _ _ _ _ _ _ _ (earlier_room n Q (S Q) ltac:(lia) Cap) A F)
   as (I & Digit & Rt & v & mid & Tail & Band & Run & Out).
 split;[rewrite <-(proj2 (family_clock D j));unfold afterDate,Q,h;lia|].
 refine (conj I (conj Digit _)).
 destruct (paid_callers _ _ _ _ _ _ _ _ v J N) as [U Y].
 destruct (resume_paid _ _ _ v (plan_head _ _ _ _ _ _ _ _ _ K B H A U) U) as [Rest Eq].
 rewrite <-Eq in Y.
 replace (S (h-1)) with h in Rest by
   (unfold h;pose proof (caller_clock D (S j));pose proof (Nat.pow_nonzero 4 (length D) ltac:(lia));nia).
 destruct (resume_root n Fb Rt D C g j (paidRows v t) x (paidRows v w) mid K X L Rest Y Out)
   as (dst & Move & Next).
 exists Rt,v,dst. exact (conj Tail (conj Band (conj (progress_trans _ _ _ _ Run Move) Next))).
Qed.
