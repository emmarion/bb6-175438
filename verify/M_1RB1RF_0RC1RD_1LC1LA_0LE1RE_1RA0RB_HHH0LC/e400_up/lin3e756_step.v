From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e476_step lin3e653_site lin3e654_focus lin3e655_edge lin3e681_map lin3e682_law lin3e682_model lin3e684_advance lin3e686_select lin3e729_inner lin3e756_rear lin3e756_wide lin3r_rules.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e221_loop lin3e476_step lin3e686_select.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv lin3e584_plan.altitude lin3e93_sweep.p4 lin3e605_dispatch.inRange startDepth lin3e643_bridge.at_frame lin3e689_law.occupiedAt lin3e694_law.driveReturn.
From L3 Require Import lin3e681_map lin3e684_advance.
Local Open Scope nat_scope.
Local Opaque lin3e626_kind.suffix lin3e740_train.trainRoom lin3e740_train.endSize lin3e741_train.bareEnd afterSweep lin3e681_scale.leafAt.
From L3 Require Import lin3e653_site lin3e654_focus lin3e655_edge lin3e682_law lin3e682_model lin3e729_inner lin3e756_wide lin3e756_rear.
Local Open Scope nat_scope.
Local Opaque beforeTwo selected pinned lastTail cutoff atCutoff.
Definition saved := list run -> list run -> Prop.
Definition sizes := bool -> nat -> Prop.
Definition RowsGuard n t u g r z h (D:saved) :=
 let k:=level n in forall c,contactState n t u g r z h c ->
 exists R T site mid,c -[tm]->+ site /\ lastTail k (k-7) R /\ pinned n (selected k) R site /\
 c -[tm]->* mid /\ beforeTwo n T mid /\ D R T.
Definition EndingGuard n (D:saved) (B:sizes) :=
 let k:=level n in forall R T mid,lastTail k (k-7) R -> beforeTwo n T mid -> D R T ->
 exists c t u,mid -[tm]->+ c /\ SweepReady n c t u /\ B t u.
Definition NextBand m t u T I :=
 exists z h,band (level m) z t u (outGap m t u T I) h.
Lemma renew_iff m t u T I dst :
 afterSweep m t u T I dst ->
 (NextBand m t u T I <->
  exists z h,Wide m t u (outGap m t u T I) (outDigit t T I) z h dst).
Proof.
 intros (_ & A & _). split.
 - intros (z & h & H). exists z,h. exact (conj A H).
 - intros (z & h & _ & H). exists z,h. exact H.
Qed.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Definition advanced n t u g r z h src (B:sizes) :=
 exists c site mid a b v T I dst,
 src -[L3]->+ c /\ contactState n t u g r z h c /\
 c -[L3]->+ site /\ atCutoff n (cutoff (level n)) site /\
 c -[L3]->* mid /\ mid -[L3]->+ a /\ SweepReady n a b v /\ B b v /\
 a -[L3]->+ dst /\ src -[L3]->+ dst /\ afterSweep (S n) b v T I dst /\
 (NextBand (S n) b v T I <->
  exists j f,Wide (S n) b v (outGap (S n) b v T I) (outDigit b T I) j f dst).
Theorem wide_step n t u g r z h src D B :
 Wide n t u g r z h src -> RowsGuard n t u g r z h D -> EndingGuard n D B ->
 startDepth (level n) (reserve_at t u)=z /\ advanced n t u g r z h src B.
Proof.
 intros W Rows End. split;[exact (chosen _ _ _ _ _ _ (proj2 W))|].
 destruct (open_wide _ _ _ _ _ _ _ _ W) as (c & P & H).
 destruct (Rows c H) as (R & U & site & mid & Visit & Rear & Pin & Move & Start & Data).
 destruct (End R U mid Rear Start Data) as (a & b & v & A & Ready & Size).
 destruct (proj1 W) as (L & Blank & _).
 assert (K:7<=level n) by (unfold level;lia).
 assert (Cut:atCutoff n (cutoff (level n)) site).
 { apply exact_site;[exact K|]. exists R. exact (conj Rear Pin). }
 pose proof (progress_trans _ _ _ _ P (evstep_progress_trans _ _ _ _ Move A)) as Lead.
 destruct (finish_ready n a b v (progress_trans _ _ _ _ Blank Lead) Ready)
   as (dst & T & I & Sweep & Out).
 exists c,site,mid,a,b. exists v,T,I,dst.
 exact (conj P (conj H (conj Visit (conj Cut (conj Move (conj A (conj Ready (conj Size
  (conj Sweep (conj (progress_trans _ _ _ _ Lead Sweep) (conj Out (renew_iff _ _ _ _ _ _ Out)))))))))))).
Qed.
