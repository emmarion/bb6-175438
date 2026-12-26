From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e655_edge lin3e682_law lin3e687_row lin3e690_price lin3e729_inner lin3e756_wide lin3e764_map lin3e769_entry lin3e769_rows lin3e776_step lin3e777_step lin3e783_ten lin3e784_law lin3e785_below lin3e785_step.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e756_wide lin3e687_row lin3e682_law lin3e764_map lin3e655_edge.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e584_row.profile lin3e41_tow.dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Local Open Scope nat_scope.
Local Opaque lin3e767_back.aboveRuns lin3e636_base.clockState lin3e20_zone.runsZ.
From Coq Require Import String.
From L3 Require Import lin3e729_inner lin3e776_step lin3e777_step lin3e784_law lin3e690_price.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque beforeTwo shortRows lin3e767_rows.aboveSaved lastTail atCutoff cutoffZ dbAt lin3e686_select.startDepth.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e769_rows lin3e769_entry lin3e783_ten lin3e785_step.
Local Open Scope nat_scope.
Local Opaque capInfo lin3e785_third.fromThird lin3e785_rows.earlySaved lin3e785_rows.prepaidRuns lin3e785_rows.prepaidTests lin3e781_cap.capTen shortInfo lin3e782_ten.earlyTen tenAfter.
From L3 Require Import lin3e785_below.
Local Open Scope nat_scope.
Local Opaque belowInfo belowPrices capPrices switchPrices history.
Definition entryPrices k z h :=
 match h with
 | Early => if Nat.eq_dec k (z+6) then capPrices k (z-1) else belowPrices k z
 | _ => switchPrices k z
 end.
Definition entryInfo k t u z h D :=
 match h with
 | Early => if Nat.eq_dec k (z+6) then capInfo k t u (z-1) else belowInfo k z
 | _ => shortInfo k z D
 end.
Definition entryTen n t u z h D c :=
 match h with
 | Early => earlyTarget n t u z c
 | _ => tenAfter n z (level n-7-z) c D
 end.
Definition entryReturn n t u z h src D :=
 let k:=level n in
 exists c R U site mid,src -[L3]->+ c /\ entryTen n t u z h D c /\
 c -[L3]->+ site /\ atCutoff n (entryCutoff k t u) site /\ lastTail k (k-7) R /\
 entryInfo k t u z h D R U /\ c -[L3]->* mid /\ beforeTwo n U mid.
Lemma standard_cutoff n t u g r z h src :
 let k:=level n in Wide n t u g r z h src -> h<>Early ->
 entryCutoff k t u=cutoffZ k z.
Proof.
 intros k W H. pose proof (proj2 W) as A. fold k in A.
 unfold entryCutoff. rewrite (chosen _ _ _ _ _ _ A).
 assert (E:z+7<=k /\ dbAt k z<u+3).
 { destruct h;cbn [band] in A;unfold affordable,lowAt in A;[lia|lia|contradiction]. }
 rewrite (proj2 (Nat.eqb_neq k (z+6)) ltac:(lia)).
 rewrite (proj2 (Nat.leb_gt (u+3) (dbAt k z)) ltac:(lia)). reflexivity.
Qed.
Theorem join_return n t u g r z h src D :
 let k:=level n in
 Wide n t u g r z h src -> (h<>Early -> history n z src D) ->
 entryPrices k z h -> entryReturn n t u z h src D.
Proof.
 intros k W Hist Tests. unfold entryReturn,entryInfo,entryTen. fold k.
 destruct h.
 - unfold k. rewrite (standard_cutoff _ _ _ _ _ _ _ _ W ltac:(discriminate)).
   exact (return_switch n z src D (Hist ltac:(discriminate)) Tests).
 - unfold k. rewrite (standard_cutoff _ _ _ _ _ _ _ _ W ltac:(discriminate)).
   exact (return_switch n z src D (Hist ltac:(discriminate)) Tests).
 - unfold entryPrices in Tests. unfold earlyTarget. fold k.
   pose proof (proj1 (proj2 W)) as Z0. fold k in Z0.
   assert (K:7<=k) by (unfold k,level;pose proof (proj1 (proj1 W));lia).
   destruct (Nat.eq_dec k (z+6)) as [Cap|Below].
   + destruct z as [|j];[lia|]. replace (S j-1) with j in * by lia.
     exact (cap_return _ _ _ _ _ _ _ W ltac:(fold k;lia) Tests).
   + exact (below_return _ _ _ _ _ _ _ W ltac:(fold k;lia) Tests).
Qed.
