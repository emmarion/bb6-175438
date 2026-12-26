From L3 Require lin3e38_lvl lin3e41_fin lin3e437_six lin3e548_cut lin3e554_source lin3e650_second lin3e653_start lin3e658_lower lin3e668_law lin3e695_line lin3e695_low lin3e729_slots lin3e766_view lin3e786_switch lin3f27_fold lin3f27_link lin3i38_root lin3v09_root lin3v18_second lin3w18_low lin3w36_row lin3x05_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3e594_prefix lin3e664_prefix lin3e664_head lin3e665_align lin3e672_lean lin3e675_zero lin3e695_drop lin3e664_solid lin3e659_bound lin3e9_unit lin3e9_inv lin3e695_turn lin3e695_edge lin3e716_rear lin3e716_turn lin3e716_iter lin3e766_roll lin3e318_three lin3e39_inst.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e716_iter.rearAfter lin3e716_iter.savedCount.
Theorem row_again d r u M v U i :
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r u -> fitsRow d r u (u/2) -> markedFrom d r u -> u<M ->
 exists w T,lin3e672_lean.walks (dP d) (rowIn d r M) [] (lin3f27_link.rowRuns d r u M v U) w T /\
   runsZ (dP d) w T=lin3f27_link.rowRuns d r u (S M) v U.
Proof.
 intros V L A Ln Du Fi Mk J.
 set (B:=lin3e729_slots.slotRuns (dP d) v U).
 assert (Half:u/2<=u) by (apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (keep_later d r u (u/2) i V L A Du Half Fi (forced_fit d r u A Fi) Mk) as Ready.
 destruct (M-u) as [|a] eqn:Ea;[lia|].
 assert (EM:u+a=M-1) by lia.
 destruct (Ready (S a)) as (Mle & Fits & Fc & Digit & Permit).
 replace (u+S a) with M in Mle,Fits,Fc,Digit,Permit by lia.
 set (h:=savedCount d r u (u/2) (S a)) in *.
 assert (Eh:h=wideMarker d r (M-1)) by (unfold h;cbn [savedCount];rewrite EM;reflexivity).
 set (Q:=rearAfter d r u (u/2) (S a) B) in *.
 assert (OutE:lin3f27_link.rowRuns d r u M v U=trailRuns (passGaps d r M h) Q).
 { unfold lin3f27_link.rowRuns,afterPasses. fold B. rewrite Ea. reflexivity. }
 assert (I:intact d r M h).
 { rewrite Eh. pose proof (proj1 (proj2 (usable d r (M-1) V))) as Us. replace (S (M-1)) with M in Us by lia. exact Us. }
 assert (Old:kept d r M h Q [(passGaps d r M h,None,None)] Q).
 { split;[exact I|]. cbn [runsZ runsA runsB]. reflexivity. }
 destruct (turn_kept _ _ _ _ _ _ _ V A Ln Permit Old Mle Fits Fc Digit)
   as (Y & pre & T1 & post & Eq & Act & Out).
 exists post,T1. split.
 - refine (lin3v09_root.walk_tail (dP d) _ [] _ pre Y post T1 _ Act). rewrite <-Eq,OutE. cbn [runsZ runsA runsB]. reflexivity.
 - rewrite (proj2 Out). unfold lin3f27_link.rowRuns,afterPasses. fold B.
   replace (S M-u) with (S (S a)) by lia. cbn [savedCount rearAfter].
   replace (u+S a) with M by lia. fold h Q. reflexivity.
Qed.
Theorem low_again d r x M U i :
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d ->
 ((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z -> durable d r (S x) -> markedFrom d r x ->
 1<=x -> x mod 2=1 -> S x<M -> (rowPrice d r x<tollL (dP d))%Z -> (rowPrice d r x<=AP (dP d))%Z ->
 lin3v18_second.layerOK d r (S x) (x/2) ->
 exists w T,lin3e672_lean.walks (dP d) (rowIn d r M) [] (lin3e766_view.retryRow d r x M U) w T /\
   runsZ (dP d) w T=lin3e766_view.retryRow d r x (S M) U.
Proof.
 intros V L A Ln Hr Du Mk X1 Od J Cheap Cap Lay.
 rewrite (lin3w36_row.retry_low d r x M U ltac:(lia) Od Cheap Cap (fun _ => Lay)).
 rewrite (lin3w36_row.retry_low d r x (S M) U ltac:(lia) Od Cheap Cap (fun _ => Lay)).
 pose proof (lin3w18_low.aligned_next d r x (proj1 V) X1 Od Mk) as Al.
 pose proof (marked_later d r (S x) (proj1 V) Hr Al) as Mk1.
 assert (Fi:fitsRow d r (S x) (S x/2)).
 { rewrite (lin3w18_low.half_odd x Od). unfold lin3v18_second.layerOK in Lay. unfold fitsRow,pays.
   destruct Lay as [Ly|[Ly P]];[left;lia|right;split;[lia|exact P]]. }
 exact (row_again d r (S x) M (lin3w36_row.crossOf d r x) U i V L A Ln Du Fi Mk1 J).
Qed.
Theorem second_again_low k C U :
 let d:=lin3e437_six.secondD k in let r:=lin3e554_source.initialUpper k in let m:=lin3e668_law.finalCall C in
 let x:=lin3e653_start.horizonX k in
 7<=k -> lin3e548_cut.firstOver k C -> 12<=C -> C mod 4=3 -> lin3e786_switch.secondToll k=false -> x mod 2=1 ->
 (rowPrice d r x<=AP (dP d))%Z -> lin3v18_second.layerOK d r (S x) (x/2) -> durable d r (S x) -> x<m ->
 exists w T,lin3e672_lean.walks (dP d) (rowIn d r (S m)) [] (lin3e786_switch.secondOut k C U) w T /\
   runsZ (dP d) w T=lin3e786_switch.secondOut k (S C) U.
Proof.
 intros d r m x K F L12 Ph Toll Od Cap Lay Du Jm.
 pose proof (lin3e653_start.computed_second k K) as X. fold x in X.
 destruct (proj1 (lin3e650_second.second_loss k x K X)) as (Lv & Pos & _ & (Low & _) & _).
 assert (V:viable d r) by exact (conj Lv (conj (lin3e38_lvl.regPL k 2 ltac:(lia)) (conj Pos Low))).
 pose proof (proj1 (proj2 (lin3e658_lower.extend_second k x K X))) as A.
 assert (Cheap:(rowPrice d r x<tollL (dP d))%Z).
 { unfold lin3e786_switch.secondToll in Toll. fold d r x in Toll. apply Z.leb_gt in Toll. exact Toll. }
 assert (Eo:lin3e786_switch.secondOut k C U=lin3e766_view.retryRow d r x (S m) U).
 { unfold lin3e786_switch.secondOut. fold d r x m. rewrite Toll. rewrite (proj2 (Nat.eqb_eq _ _) Od). reflexivity. }
 assert (Eo2:lin3e786_switch.secondOut k (S C) U=lin3e766_view.retryRow d r x (S (S m)) U).
 { unfold lin3e786_switch.secondOut. fold d r x. rewrite Toll. rewrite (proj2 (Nat.eqb_eq _ _) Od).
   rewrite (lin3x05_slot.final_next C L12 Ph). reflexivity. }
 rewrite Eo,Eo2.
 assert (X1:1<=x) by (destruct x as [|x'];[discriminate Od|lia]).
 exact (low_again d r x (S m) U 1 V eq_refl A (lin3e695_line.second_lined k K) (lin3e41_fin.hres3_T k ltac:(lia)) Du
   (lin3e695_low.second_marks k x K X) X1 Od ltac:(lia) Cheap Cap Lay).
Qed.
Theorem rows_again d r u M v ws X i :
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r u -> fitsRow d r u (u/2) -> markedFrom d r u -> u<M ->
 exists w T,lin3e672_lean.walks (dP d) (rowIn d r M) [] (lin3f27_fold.rowsRuns ((d,r,u,M,v)::ws) X) w T /\
   runsZ (dP d) w T=lin3f27_fold.rowsRuns (lin3i38_root.bump ((d,r,u,M,v)::ws)) X.
Proof.
 intros V L A Ln Du Fi Mk J. cbn [lin3f27_fold.rowsRuns lin3i38_root.bump].
 exact (row_again d r u M v (lin3f27_fold.rowsRuns ws X) i V L A Ln Du Fi Mk J).
Qed.
Theorem rows_again_low d r x M ws X i :
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d ->
 ((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z -> durable d r (S x) -> markedFrom d r x ->
 x mod 2=1 -> S x<M -> lin3v18_second.layerOK d r (S x) (x/2) ->
 exists w T,lin3e672_lean.walks (dP d) (rowIn d r M) [] (lin3f27_fold.rowsRuns ((d,r,S x,M,lin3w36_row.crossOf d r x)::ws) X) w T /\
   runsZ (dP d) w T=lin3f27_fold.rowsRuns (lin3i38_root.bump ((d,r,S x,M,lin3w36_row.crossOf d r x)::ws)) X.
Proof.
 intros V L A Ln Hr Du Mk Od J Lay.
 assert (X1:1<=x) by (destruct x as [|x'];[discriminate Od|lia]).
 pose proof (lin3w18_low.aligned_next d r x (proj1 V) X1 Od Mk) as Al.
 pose proof (marked_later d r (S x) (proj1 V) Hr Al) as Mk1.
 assert (Fi:fitsRow d r (S x) (S x/2)).
 { rewrite (lin3w18_low.half_odd x Od). unfold lin3v18_second.layerOK in Lay. unfold fitsRow,pays.
   destruct Lay as [Ly|[Ly P]];[left;lia|right;split;[lia|exact P]]. }
 exact (rows_again d r (S x) M _ ws X i V L A Ln Du Fi Mk1 J).
Qed.
