From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e41_tow lin3e550_first lin3e584_plan lin3e584_row lin3e597_cut lin3e614_seed lin3e615_edit lin3e617_lift lin3e617_path lin3e619_guard lin3e621_exit lin3e623_resume lin3e687_range lin3e688_clock lin3e688_credit lin3e688_leaf lin3e688_plan lin3e91_chain lin3i14_e606_gate lin3i14_e612_all lin3i14_e688_entry lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e584_plan lin3e597_cut lin3e91_chain lin3i14_e606_gate lin3i14_e612_all lin3e615_edit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e597_height.contactHeight altitude lin3e93_sweep.p4.
From L3 Require Import lin3e91_chain lin3b2_rle lin3e687_range lin3e621_exit lin3e550_first lin3e688_plan lin3e688_leaf.
Local Open Scope nat_scope.
Local Opaque lin3e687_row.dbAt exitRear.
From L3 Require Import lin3i14_e688_entry lin3e688_credit lin3e623_resume lin3e617_path lin3e617_lift lin3e614_seed lin3e619_guard lin3e41_tow lin3e584_row lin3e688_clock lin3e597_cut.
Local Open Scope nat_scope.
Definition mergedAt n bare q rho t dst :=
 let k:=level n in let d:=profile k (S t) in let g:=rowClock k t in
 exists R v ds x, snd (exitRear bare q (altitude k (S t)) rho)=den R 0inf /\
 exitBand q (altitude k (S t)) v /\ firstPrice k x /\ length ds=S (S (S t)) /\
 due ds 3 /\ clockAt ds 3<=x /\
 shortInterval (dP d) (g 0) (sendAt k t v) /\
 lin3e617_lift.pending n (Fb1R (S n)) R ds (dP d) g 1 (merged (dP d) (g 0) (sendAt k t v)) dst.
Theorem depth_merge n bare q gd rho src t :
 let k:=level n in
 LevelInv n bare q gd rho src -> t+7<=k -> fitsDepth k t bare q gd ->
 exists dst,src -[tm]->+ dst /\ mergedAt n bare q rho t dst.
Proof.
 intros k A L G. assert (K:7<=k) by lia.
 destruct (paid_entry_depth n bare q gd rho src t A L G)
    as (s & Run & R & v & w & x & Rear & B & J & X & Hours & Free).
 destruct (J v (proj1 (paid_band k t bare q gd v K L G B))) as [Rest T].
 rewrite touch_launch in Free.
 destruct (resume_three n (Fb1R (S n)) R _ _ _ (S (S t)) (S (localAsk t)) x (paidRows v w) s
   K X ltac:(lia) Rest T Free) as (ds & c & Len & D & Path & Pending).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (short_payment k t bare q gd v x y K L X Y G B) as Short.
 exists c. split;[exact (progress_trans _ _ _ _ Run Path)|].
 exists R,v,ds,x. refine (conj Rear (conj B (conj X (conj Len (conj D _))))).
 split;[rewrite (proj1 (request_hours ds t Len));exact Hours|exact (conj Short Pending)].
Qed.
