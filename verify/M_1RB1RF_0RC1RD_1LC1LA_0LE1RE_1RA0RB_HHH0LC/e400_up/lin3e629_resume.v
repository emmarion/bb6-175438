From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e514_deficit lin3e525_bridge lin3e525_depth lin3e548_count lin3e549_bounds lin3e550_first lin3e551_gap lin3e555_age lin3e595_calls lin3e614_lift lin3e614_run lin3e617_lift lin3e617_path lin3e626_clock lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e595_calls lin3e514_deficit lin3e549_bounds lin3e550_first lin3e551_gap lin3e555_age.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e525_bridge lin3e525_depth lin3e548_count lin3e614_lift lin3e614_run.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque firstPrice resumeAt lin3e578_head.rootCall freeAt ageBase lin3e223_place.upperP lin3e540_touch.atDate.
From L3 Require Import lin3e617_path lin3e617_lift lin3e626_clock.
Local Open Scope nat_scope.
Theorem resume_root n Fb R D C g j w x z c :
 let k:=level n in let h:=clockAt D (S j) in
 7<=k -> firstPrice k x -> h<=x ->
 resumeAt k h z -> callers D (upstairs k) (ageBase k) (List.tl z) C g (S j) w ->
 freeAt n Fb R (afterDate D j) z c ->
 exists dst,c -[tm]->+ dst /\ lin3e617_lift.pending n Fb R D C g (S j) w dst.
Proof.
 intros k h K X L Start T H. rewrite (proj1 (family_clock D j)) in H. fold h in H.
 destruct (resume_calls k h x 0 z (List.tl z) K X ltac:(lia) Start ltac:(repeat split))
   as (s & Run & End & Eq).
 rewrite Nat.add_0_r in End.
 pose proof (proj2 (ceiling_count n (callDate h) (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K)
    (regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)))) as B.
 assert (J:launch h+3=callDate h) by (unfold launch,callDate;lia).
 destruct (run_flat n Fb R (launch h) 2 false 0 z false s c
    (earlier_room n (launch h+3) (S (callDate h)) ltac:(lia) B) Run H) as (dst & P & F).
 rewrite J in F. exists dst. split;[exact P|]. exists s.
 split;[exact End|]. rewrite Eq. exact (conj T F).
Qed.
