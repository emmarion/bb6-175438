From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e20_zone lin3e91_chain lin3e223_place lin3e702_case lin3e705_gate lin3e96_ind lin3e705_end lin3e707_start lin3e37_lean lin3e107_cfold lin3e130_ind lin3e608_fold lin3e331_unit lin3b2_rle lin3e707_law lin3e708_row lin3e709_finish lin3e709_stock lin3e9_inv lin3e710_exact lin3e710_plan lin3e710_rear lin3e710_pass lin3e105_skel lin3e712_rest lin3e51_sweepv lin3e712_view lin3e714_unit lin3e714_read lin3e714_digit lin3e716_rise lin3e715_walk lin3e758_meter lin3e760_motion.
Import ListNotations.
From L3 Require Import lin3e760_fold lin3e760_stock lin3e758_cash lin3e758_cost lin3e395_band lin3e760_root lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition carry_atHead cap n q R dst :=
 let k:=level n in
 exists d W G t,atGap k (Nat.even (stock n q)) (sweepSize n q) d /\ Rep d W G /\
 dst=counted (S n) d W G t (fun r=>trailR (exposed k q) (den R r)) /\ meter cap d W G t.
Theorem carry_pass_exact cap n q R c :
 let k:=level n in let m:=S n in let g:=externalGap k q in
 (initial_width (S n) (Fb1R (S n))<=cap)%Z -> 7<=k -> lowerBand k q -> Nat.even m=true -> leftCount m=1 ->
 (L6K k<=g)%N ->
 metFold m (Fb1R m) 3 (L6K k) (behind n q g (trailRuns (headGaps k q) R)) c ->
 exists dst,c -[tm]->* dst /\ carry_atHead cap n q R dst.
Proof.
 intros k m g Bound K H E L P (W & t & V & -> & Meter).
 destruct (lead_pass m (Fb1R m) E L) as (a & J & F).
 destruct (met_read_stock n q g a K H E L P F) as (d & obj & len & D & Bill & A & Eq).
 pose proof (StepOKC_trans _ _ _ _ _ _ _ (vtrainC_ok _ _ _ J) D) as Run.
 destruct (Run _ _ V (Lpin m) t (trailR (exposed k q) (den R 0inf)))
    as (Y & G & u & B & X & Count).
 specialize (Eq (trailRuns (headGaps k q) R)).
 rewrite trailRuns_den in Eq.
 change (den (behind n q g (trailRuns (headGaps k q) R)) 0inf=
   obj (trailR (exposed k q) (den R 0inf))) in Eq.
 rewrite <-Eq,<-lin3e331_unit.markers in X.
 eexists. split;[exact X|]. exists d,Y,G,u. refine (conj A (conj B (conj eq_refl _))).
 assert (Vs:valid (sEA m (Fb1R m))) by (do 2 eexists;exact V).
 pose proof (Z.le_trans _ _ _ Meter (proj1 (Z.add_le_mono_r _ _ _) Bound)) as Budget.
 exact (meter_move cap (sEA m (Fb1R m)) W _ t _ _ _ _ _ Budget
   (plus_cost _ _ _ _ _ (train_cost _ _ _ Vs J) (Bill (stay_valid _ _ _ _ Vs (vtrainC_ok _ _ _ J)))) Count).
Qed.
Theorem carry_trail_to_head cap n q R c :
 let k:=level n in let m:=S n in let g:=externalGap k q in
 (initial_width (S n) (Fb1R (S n))<=cap)%Z -> 7<=k -> lowerBand k q -> Nat.even m=true -> leftCount m=1 ->
 (L6K k<=g)%N ->
 readyWith n (Fb1R m) q g (trailRuns (headGaps k q) R) c ->
 exists dst,c -[tm]->+ dst /\ carry_atHead cap n q R dst.
Proof.
 intros k m g Bound K H E L P Start.
 destruct (fourth_room n q K H) as (A & I & N & T).
 destruct (fourth_amount k q K H) as (Exp & Bill).
 fold k in T. rewrite <-T in Exp,Bill.
 destruct (keep_trail n _ (tailPairs q) (tailBase k q) (tailWait q) c _ _
   A ltac:(unfold tailWait;lia) I N Exp Bill P Start) as (x & U & B).
 destruct (met_keep_single n _ _ _ _ x _ _ E L I N B) as (y & V & F).
 destruct (carry_pass_exact cap n q R y Bound K H E L P F) as (dst & W & D).
 exists dst. split;[|exact D].
 exact (progress_evstep_trans _ _ _ _ (evstep_progress_trans _ _ _ _ U V) W).
Qed.
Definition carry_beforeHigh cap n q T dst :=
 let k:=level n in
 exists s W G t,atGap k (Nat.even (stock n q)) (sweepSize n q) s /\ Rep s W G /\
 dst=counted (S n) s W G t
   (fun r=>objsV [highObject k q] (trailR (previousGaps k q) (den T r))) /\ meter cap s W G t.
Theorem carry_read_to_high cap n q T dst :
 let k:=level n in 7<=k -> lowerBand k q ->
 carry_atHead cap n q (lastObject k q (trailRuns (previousGaps k q) T)) dst ->
 carry_beforeHigh cap n q T dst.
Proof.
 intros k K H (s & W & G & t & B & A & D & Meter).
 exists s,W,G,t. split;[exact B|]. split;[exact A|].
 unfold counted,exposed in *. fold k in D. rewrite (proj1 (no_prefix k q K H)),unpack_front,trailRuns_den in D.
 exact (conj D Meter).
Qed.
Definition carry_afterHigh cap n q T dst :=
 let k:=level n in
 exists d W G t,outputPhase 9 (upperP k) (Nat.even (stock n q)) (sweepSize n q)
   (rN (paidGap k q)) d /\ Rep d W G /\
 dst=counted (S n) d W G t (fun r=>trailR (previousGaps k q) (den T r)) /\ meter cap d W G t.
Theorem carry_high_step cap n q T c :
 let k:=level n in 7<=k -> lowerBand k q -> exactHead k q ->
 carry_beforeHigh cap n q T c -> exists dst,c -[tm]->* dst /\ carry_afterHigh cap n q T dst.
Proof.
 intros k K H X (s & W & G & t & A & V & -> & Meter).
 destruct (high_read n q s K H X A) as (d & E & B).
 destruct (full_motion _ _ _ _ E _ _ V (Lpin (S n)) t
    (trailR (previousGaps k q) (den T 0inf))) as (W1 & G1 & t1 & F & Run & Eq).
 eexists. split;[exact Run|]. exists d,W1,G1,t1. exact (conj B (conj F (conj eq_refl (meter_full cap _ _ _ _ _ _ _ _ _ _ Meter V E Eq)))).
Qed.
Definition carry_pastUnit cap n q T dst :=
 let k:=level n in
 exists d W G t,outputPhase 9 (upperP k) (Nat.even (stock n q)) (sweepSize n q) 3 d /\
 Rep d W G /\ dst=counted (S n) d W G t (fun r=>trailR (previousGaps k q) (den T r)) /\ meter cap d W G t.
Theorem carry_through_unit cap n q T c :
 let k:=level n in 7<=k -> lowerBand k q -> exactHead k q ->
 carry_beforeHigh cap n q T c -> exists dst,c -[tm]->* dst /\ carry_pastUnit cap n q T dst.
Proof.
 intros k K H X A.
 destruct (carry_high_step cap n q T c K H X A) as (dst & U & B).
 unfold carry_afterHigh in B. fold k in B. rewrite (end_digit k q K H) in B.
 exists dst. exact (conj U B).
Qed.
Theorem carry_through_previous cap n q T c :
 let k:=level n in 7<=k -> lowerBand k q ->
 carry_pastUnit cap n q T c -> exists dst,c -[tm]->* dst /\ metJoined cap n q T dst.
Proof.
 intros k K H (s & W & G & t & B & A & -> & Meter).
 destruct (read_previous n q s K H B) as (d & E & V).
 destruct (vtrainC_ok _ _ _ E _ _ A (Lpin (S n)) t (den T 0inf)) as (W1 & G1 & t1 & F & Run & Eq).
 rewrite <-lin3e331_unit.markers in Run.
 eexists. split;[exact Run|]. exists d,W1,G1,t1. exact (conj V (conj F (conj eq_refl (meter_train cap _ _ _ _ _ _ _ _ _ Meter A E Eq)))).
Qed.
Theorem carry_sweep_with cap n q T c :
 let k:=level n in (initial_width (S n) (Fb1R (S n))<=cap)%Z -> 7<=k -> lowerBand k q -> Nat.even (S n)=true ->
 leftCount (S n)=1 -> upWith n q T c ->
 exists dst,c -[tm]->+ dst /\ metJoined cap n q T dst.
Proof.
 intros k Bound K H E L A.
 destruct (keep_rear n q c (trailRuns (previousGaps k q) T) K H A)
   as (X & u & Y & Start).
 set (R:=lastObject k q (trailRuns (previousGaps k q) T)).
 change (readyWith n (Fb1R (S n)) q (externalGap k q) (trailRuns [] R) u) in Start.
 rewrite <-(proj1 (no_prefix k q K H)) in Start.
 destruct (carry_trail_to_head cap n q R u Bound K H E L (proj1 X) Start) as (mid & U & D).
 destruct (carry_through_unit cap n q T mid K H X (carry_read_to_high cap n q T mid K H D)) as (v & V & End).
 destruct (carry_through_previous cap n q T v K H End) as (dst & W & Finish).
 exists dst. split;[|exact Finish].
 exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Y U) (evstep_trans _ _ _ _ V W)).
Qed.
