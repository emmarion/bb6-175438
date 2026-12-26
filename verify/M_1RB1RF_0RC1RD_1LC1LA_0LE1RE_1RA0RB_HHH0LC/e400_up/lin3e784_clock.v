From L3 Require lin3e584_row lin3e634_seed lin3e635_stream lin3e636_base lin3e636_ports lin3e653_find lin3e653_site lin3e763_chain lin3e764_clock lin3e781_fields lin3e782_date.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_row lin3e634_seed lin3e635_stream lin3e636_base lin3e636_ports lin3e653_find lin3e653_site lin3e763_chain lin3e764_clock lin3e781_fields lin3e782_date.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e653_start.horizonX lin3e653_start.horizonY limitAt lin3e570_row.rowFund lin3e583_block.routePaid lin3e39_inst.lamT lin3e632_row.exactRow lin3e570_row.present.
Definition stampE z i u :=
 if i <? 4+z then stampZ z i u else 4^i*(u+4)-4^(4+z)-5.
Definition dateE z s := stampE z (tier s) (age s).
Definition timedE z i (Q:nat->nat) :=
 forall u,1<=u -> Q u+5+4^(4+z)=4^i*(u+4).
Definition firstDate k z j := visitDate (windowRows k z) (j-1).
Lemma initial_time k z : timedE z (4+z) (firstDate k z).
Proof.
 intros u U. pose proof (early_stamp (windowRows k z) z 0 u (window_length k z) U) as A.
 rewrite Nat.add_0_r in A. exact A.
Qed.
Lemma next_time z i Q : timedE z i Q -> timedE z (S i) (shiftedDate Q 5).
Proof.
 intros T u U. unfold shiftedDate. rewrite T by (unfold parent_age;lia).
 unfold parent_age. rewrite Nat.pow_succ_r'. ring.
Qed.
Lemma stamp_time z i Q u : 4+z<=i -> timedE z i Q -> 0<u -> Q u=stampE z i u.
Proof.
 intros L H U. unfold stampE. rewrite (proj2 (Nat.ltb_ge i (4+z)) L).
 specialize (H u U). lia.
Qed.
Fixpoint locateE k i b r m s {struct b} :=
 match b with
 | 0=>let d:=profile k i in update s (3+i) d r m (limitAt d r m)
 | S a=>
   let d:=profile k i in let u:=limitAt d r m in
   locateE k (S i) a (next_input d r 5) ((u-5-4)/4) (update s (3+i) d r m u)
 end.
Definition selectE k z :=
 let '(m,s):=ordinary k z in
 locateE k (S z) (k-7-z) (prior k z) (S m) s.
