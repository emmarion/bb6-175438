From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e655_edge lin3e682_law lin3e687_row lin3e729_inner lin3e756_step lin3e756_wide lin3e767_back lin3e777_choice lin3e782_ten lin3e783_ten lin3e784_law lin3e785_rows lin3e785_third.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e756_wide lin3e687_row lin3e782_ten lin3e682_law lin3e655_edge.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e584_row.profile lin3e41_tow.dP lin3e617_path.clockAt lin3e570_slots.keptAt.
From L3 Require Import lin3e767_back.
Local Open Scope nat_scope.
Local Opaque aboveRuns lin3e636_base.clockState lin3e20_zone.runsZ.
From Coq Require Import String.
From L3 Require Import lin3e729_inner lin3e756_step lin3e777_choice lin3e784_law.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque beforeTwo lastTail atCutoff lin3e764_map.cutoffZ dbAt lin3e686_select.startDepth.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e783_ten lin3e785_rows lin3e785_third.
Local Open Scope nat_scope.
Local Opaque fromThird earlySaved prepaidRuns prepaidTests lin3e781_cap.capTen earlyTen.
Definition belowInfo k z : lin3e756_step.saved := fun R U =>
 let a:=k-7-z in
 exists w,U=fromThird k z (prepaidRuns k z a w R) /\ earlySaved k z a w R.
Definition belowPrices k z :=
 aboveTests k z /\ prepaidTests k z (k-7-z) /\ thirdSwitch k.
Theorem below_return n t u g r z src :
 let k:=level n in
 Wide n t u g r z Early src -> z+7<=k -> belowPrices k z ->
 exists c R U site mid,src -[L3]->+ c /\ earlyTen n z (k-7-z) c /\
 c -[L3]->+ site /\ atCutoff n (entryCutoff k t u) site /\ lastTail k (k-7) R /\
 belowInfo k z R U /\ c -[L3]->* mid /\ beforeTwo n U mid.
Proof.
 intros k W E (Base & High & Price). set (a:=k-7-z) in *.
 assert (K:k=z+a+7) by (unfold a;lia).
 destruct (below_cap _ _ _ _ _ _ _ a W (eq_sym K)) as (c & P & Ten).
 destruct (early_to_third n z a c K Ten Base High) as
   (R & w & site & y & Data & Tail & Visit & Pin & Move & Start).
 destruct (third_return n z (prepaidRuns k z a w R) y ltac:(fold k;lia) Price Start)
    as (mid & Step & Done).
 exists c,R,(fromThird k z (prepaidRuns k z a w R)),site,mid.
 split;[exact P|]. split;[exact Ten|]. split;[exact Visit|]. split.
 - unfold entryCutoff. rewrite (chosen k _ _ _ _ _ (proj2 W)).
   rewrite (proj2 (Nat.eqb_neq k (z+6)) ltac:(lia)).
   rewrite (proj2 (Nat.leb_le (u+3) (dbAt k z)) (proj2 (proj1 (proj2 (proj2 W))))).
   exact (read_early n z R site E Tail Pin).
 - split;[exact Tail|]. split;[exists w; exact (conj eq_refl Data)|].
   exact (conj (evstep_trans _ _ _ _ Move Step) Done).
Qed.
