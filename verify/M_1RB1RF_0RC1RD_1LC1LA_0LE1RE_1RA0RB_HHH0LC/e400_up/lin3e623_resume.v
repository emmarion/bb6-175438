From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e514_deficit lin3e525_bridge lin3e525_depth lin3e548_count lin3e549_bounds lin3e550_first lin3e551_gap lin3e555_age lin3e595_calls lin3e614_lift lin3e614_run lin3e614_seed lin3e614_tower lin3e617_lift lin3e617_path lin3e623_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e595_calls lin3e514_deficit lin3e549_bounds lin3e550_first lin3e551_gap lin3e555_age.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e525_bridge lin3e525_depth lin3e548_count lin3e614_seed lin3e614_tower lin3e614_lift lin3e614_run.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque firstPrice resumeAt lin3e578_head.rootCall freeAt ageBase lin3e223_place.upperP lin3e540_touch.atDate duration.
From L3 Require Import lin3e623_chain lin3e617_lift lin3e617_path lin3e614_seed.
Local Open Scope nat_scope.
Theorem resume_three n Fb R C g send dep u x z c :
 let k:=level n in let q:=duration dep in
 7<=k -> firstPrice k x -> u+q<=x -> resumeAt k u z ->
 plannedCalls dep C g send (upstairs k) (ageBase k) u (List.tl z) ->
 freeAt n Fb R (launch u) z c ->
 exists ds dst,length ds=S dep /\ due ds 3 /\ c -[tm]->+ dst /\
   lin3e617_lift.pending n Fb R ds C g 1 (merged C (g 0) send) dst.
Proof.
 intros k q K X L Start T H.
 destruct T as (w & ds & Len & E & _ & B3 & W & A).
 destruct (resume_calls k u x q z w K X L Start (A false 0)) as (s & Run & End & Eq).
 pose proof (proj2 (ceiling_count n (callDate (u+q)) (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K)
    (regular_limit k x (callDate (u+q)) K X ltac:(unfold callDate;lia)))) as B.
 assert (J:launch u+(3+4*q)=callDate (u+q)) by (unfold launch,callDate;lia).
 assert (Less:launch u+(3+4*q)<=S (callDate (u+q))) by lia.
 destruct (run_flat n Fb R (launch u) (2+4*q) false 0 z false s c
    (earlier_room n _ _ Less B) Run H) as (dst & P & F).
 change (freeAt n Fb R (launch u+(3+4*q)) s dst) in F. rewrite J in F.
 exists ds,dst. refine (conj Len (conj B3 (conj P _))).
 exists s. rewrite E. split;[exact End|]. split;[rewrite Eq;exact W|exact F].
Qed.
