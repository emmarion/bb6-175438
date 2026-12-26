From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e655_edge lin3e682_law lin3e729_inner lin3e756_step lin3e756_wide lin3e764_law lin3e767_back lin3e776_step lin3e777_choice lin3e777_step lin3e781_cap lin3e784_law lin3e785_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e756_wide lin3e764_law lin3e682_law lin3e655_edge lin3e781_cap.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e584_row.profile lin3e41_tow.dP lin3e617_path.clockAt lin3e570_slots.keptAt.
From L3 Require Import lin3e767_back.
Local Open Scope nat_scope.
Local Opaque aboveRuns lin3e636_base.clockState lin3e20_zone.runsZ.
From Coq Require Import String.
From L3 Require Import lin3e729_inner lin3e756_step lin3e776_step lin3e777_choice lin3e777_step lin3e784_law lin3e785_cap.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque beforeTwo shortRows lin3e767_rows.aboveSaved lastTail atCutoff lin3e764_map.cutoffZ lin3e687_row.dbAt lin3e686_select.startDepth.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Definition capInfo k t u j : lin3e756_step.saved := fun R U =>
 exists s, U=shortRows k j s R /\ capSaved k t u j R s.
Definition capPrices k j := aboveTests k j /\ thirdSwitch k.
Theorem cap_return n t u g r j src :
 let k:=level n in
 Wide n t u g r (S j) Early src -> k=j+7 -> capPrices k j ->
 exists c R U site mid,src -[L3]->+ c /\ capTen n t u (S j) c /\
 c -[L3]->+ site /\ atCutoff n (entryCutoff k t u) site /\ lastTail k (k-7) R /\
 capInfo k t u j R U /\ c -[L3]->* mid /\ beforeTwo n U mid.
Proof.
 intros k W E [Base Price].
 destruct (early_cap _ _ _ _ _ _ _ W ltac:(fold k;lia)) as (c & P & Ten).
 destruct (cap_to_third _ _ _ _ _ E Ten Base) as
   (R & s & site & a & Data & Tail & Visit & Pin & Move & Start).
 destruct (switch_return n j s R a ltac:(fold k;lia) Price Start) as (mid & Step & Done).
 exists c,R,(shortRows k j s R),site,mid.
 split;[exact P|]. split;[exact Ten|]. split;[exact Visit|]. split.
 - unfold entryCutoff. rewrite (chosen k _ _ _ _ _ (proj2 W)).
   rewrite (proj2 (Nat.eqb_eq k (S j+6)) ltac:(lia)). replace (S j-1) with j by lia.
   exact (exact_shift n j R site ltac:(fold k;lia) Tail Pin).
 - split;[exact Tail|]. split;[exists s; exact (conj eq_refl Data)|].
   exact (conj (evstep_trans _ _ _ _ Move Step) Done).
Qed.
