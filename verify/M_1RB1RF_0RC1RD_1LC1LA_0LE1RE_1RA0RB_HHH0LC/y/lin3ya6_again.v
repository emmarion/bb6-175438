(* lin3ya6_again (stage lin3ya6): ONE MORE WALK THROUGH ANY ROW TWO, at the date S finalCall C.
   lin3x05_three.second_again has it for a PAID row two.  An unpaid row two is the same scene: after its short first turn it is a counter from the date S x (x = horizonX k)
   with the first marker x/2 over some runs B, and lin3e771_walk.next_pass is its next ordinary turn, whatever B is.
     low_again   : that turn, for every B (so for the odd row, the spent slot at 2 mod 4 and the bare gap at 0 mod 4 alike);
     any_again   : lin3ya6_three.again from secondOut k C U to secondOut k (S C) U, row two paid or not;
     bare_again  : the same for lin3xi2_visit.extraTwo.
   Nothing new on the tape.  Level a variable. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ya6_three lin3xi2_visit lin3e771_walk lin3e771_resume lin3e767_resume lin3e766_growth lin3e766_roll lin3e766_view lin3e786_ready lin3e786_switch lin3e716_iter lin3e664_prefix lin3e695_edge lin3x05_slot lin3e671_law lin3e668_law lin3e653_start.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e227_upper lin3e437_six lin3e554_source lin3e570_row lin3e653_start lin3e659_bound lin3e664_prefix lin3e668_law lin3e671_law lin3e672_lean lin3e695_edge lin3e716_iter lin3e729_caller lin3e766_growth lin3e766_roll lin3e766_view lin3e786_ready lin3e786_switch.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt tollL horizonX finalCall rearAfter initialUpper rowPrice rowIn secondD lin3e594_prefix.passGaps.
Theorem low_again k C B :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalCall C in
 7<=k -> lin3e548_cut.firstOver k C -> (rowPrice d r x<tollL (dP d))%Z ->
 walks (dP d) (rowIn d r (S m)) [] (afterPasses d r (S x) (x/2) (S m) B) [] (afterPasses d r (S x) (x/2) (S (S m)) B).
Proof.
 intros d r x m K F Cheap.
 pose proof (proj1 (final_bounds k C K F)) as J. fold x m in J.
 destruct (second_ready k x m K (computed_second k K) J) as [(_ & Loss & _) Ready].
 destruct (Ready ltac:(lia)) as (V & L & Rap & Long & Line & Dig).
 apply (lin3e771_walk.next_pass d r (S x) (x/2) (S m) B V Rap Line ltac:(lia)).
 - destruct (lin3e664_prefix.usable d r x V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r x) (x/2)) as [A|A].
   + exfalso. exact (proj1 (Z.lt_nge _ _) Cheap (proj1 (first_iff d r x V Rap) (or_introl A))).
   + replace (x/2) with (wideMarker d r x) by lia. exact Good.
 - apply (restart_visits d r 1 x V L Rap Long Dig). change (dM d<rowPrice d r x)%Z. destruct Loss as [E|A];[exfalso;clear - E J;lia|exact A].
Qed.
Theorem any_again k U : 7<=k -> rootDate k mod 4=3 -> 12<=rootDate k ->
 lin3ya6_three.again k (secondOut k (rootDate k) U) (secondOut k (S (rootDate k)) U).
Proof.
 intros K M L. destruct (secondToll k) eqn:Tl;[exact (lin3ya6_three.paid_again k U K M Tl)|].
 pose proof (root_date k K) as F.
 assert (Cheap:(rowPrice (secondD k) (initialUpper k) (horizonX k)<tollL (dP (secondD k)))%Z) by (unfold secondToll in Tl;cbv zeta in Tl;apply Z.leb_gt;exact Tl).
 pose proof (proj1 (final_bounds k (rootDate k) K F)) as J.
 unfold lin3ya6_three.again. cbv zeta. unfold secondOut. rewrite Tl. rewrite (lin3x05_slot.final_next _ L M).
 destruct (horizonX k mod 2=?1).
 - unfold retryRow,returnedRuns.
   rewrite (proj2 (Nat.ltb_lt (horizonX k) (S (finalCall (rootDate k)))) ltac:(lia)),(proj2 (Nat.ltb_lt (horizonX k) (S (S (finalCall (rootDate k))))) ltac:(lia)),(proj2 (Z.ltb_lt _ _) Cheap). cbn [andb].
   destruct (returnFields _ _ _) as [[[j G] a] b]. eexists. eexists.
   split;[exact (low_again k (rootDate k) _ K F Cheap)|reflexivity].
 - unfold lin3e767_resume.afterPaid. cbv zeta. eexists. eexists. split;[exact (low_again k (rootDate k) _ K F Cheap)|reflexivity].
Qed.
Theorem bare_again k A : 7<=k -> rootDate k mod 4=3 -> 12<=rootDate k -> secondToll k=false ->
 lin3ya6_three.again k (lin3xi2_visit.extraTwo k (S (finalCall (rootDate k))) A) (lin3xi2_visit.extraTwo k (S (finalCall (S (rootDate k)))) A).
Proof.
 intros K M L Tl. pose proof (root_date k K) as F.
 assert (Cheap:(rowPrice (secondD k) (initialUpper k) (horizonX k)<tollL (dP (secondD k)))%Z) by (unfold secondToll in Tl;cbv zeta in Tl;apply Z.leb_gt;exact Tl).
 rewrite (lin3x05_slot.final_next _ L M). unfold lin3ya6_three.again,lin3xi2_visit.extraTwo,lin3e771_resume.afterExtra. cbv zeta.
 eexists. eexists. split;[exact (low_again k (rootDate k) _ K F Cheap)|reflexivity].
Qed.
