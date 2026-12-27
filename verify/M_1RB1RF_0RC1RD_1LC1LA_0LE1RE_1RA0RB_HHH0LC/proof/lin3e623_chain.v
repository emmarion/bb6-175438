From L3 Require Import e17_to_f74_low e246_to_i25_sizes e343_to_e695_law e39_to_w08_pow e491_to_e706_join e558_to_h89_step e570_to_e617_path
 e583_to_e619_place.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e41_tow.
Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e565_seed lin3e570_row lin3e570_lift lin3e570_ready lin3e570_chain lin3e583_pass
 lin3e583_block lin3e614_save lin3e614_tower lin3e617_path lin3e583_chain lin3e570_slots lin3e614_route lin3e614_seed.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition plannedCalls dep C g u P f h z :=
 exists w ds, length ds=S dep /\ clockAt ds 1=h+duration dep /\
   clockAt ds 3=h+2*duration dep /\ due ds 3 /\
   callers ds P f w C g 1 (merged C (g 0) u) /\
   forall a p,routeActions P f h (duration dep) a p z a p w.
Lemma first_caller d r v f z :
 RegA (dP d) -> dP f=Pnx (dP d) -> RegA (dP f) ->
 loneAdmission f (childClock d r 0) ->
 (forall i,i<=3 -> routePaid d r i) -> wideCredit (dP d) v ->
 emptySlots d r 5 (N.of_nat v) z [] ->
 plannedCalls 0 (dP f) (childClock d r) (sentAt d r 5 (N.of_nat v)) (dP d) (rowIn d r) 5 z.
Proof.
 intros R E F A B L T.
 destruct (wide_route d r v f z false 0 R E F A (fun i J=>B i ltac:(lia)) L T)
    as (_ & _ & w & Run & O).
 exists w,[(d,r)]. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[exact (conj B I)|]. split.
 - rewrite E. exact (oneCaller d r [] w _ _ _ 1 _ R O (noCaller _ _ _ _)).
 - intros a p. exact (relabel _ _ _ _ _ _ _ _ _ _ _ Run).
Qed.
Lemma add_caller dep C g u d r h z t :
 RegA (dP d) ->
 (forall i,i<=h+2*duration dep -> routePaid d r i) ->
 overRow d r h z t ->
 plannedCalls dep C g u (Pnx (dP d)) (childClock d r) h t ->
 plannedCalls (S dep) C g u (dP d) (rowIn d r) (thirdDate h) z.
Proof.
 intros R B T (w & ds & L & E & D & Pay & A & U).
 destruct (route_chain d r h (duration dep) z t false 0 false 0 w R
   (fun i J=>B i ltac:(lia)) T (U false 0)) as (s & Run & O).
 exists s,((d,r)::ds). split;[cbn [length];rewrite L;reflexivity|].
 split;[cbn [clockAt duration];rewrite E;unfold thirdDate;lia|].
 split;[cbn [clockAt duration];rewrite D;unfold thirdDate;lia|].
 split;[split;[rewrite D;exact B|exact Pay]|]. split.
 - apply (oneCaller d r ds s w _ _ _ _ R);[rewrite E;exact O|exact A].
 - intros a p. exact (relabel _ _ _ _ _ _ _ _ _ _ _ Run).
Qed.
