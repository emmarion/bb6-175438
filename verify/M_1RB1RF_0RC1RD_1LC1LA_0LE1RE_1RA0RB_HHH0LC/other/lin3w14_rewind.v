From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1 lin3e20_zone lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e35_kap lin3e38_lvl lin3e41_tow lin3e504_hist lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e669_origin lin3e671_law lin3e675_zero lin3e695_base lin3e695_drop lin3e695_law lin3e696_room lin3e699_bound lin3e699_guard lin3e714_reserve lin3e714_train lin3e716_iter lin3e716_rear lin3e717_lean lin3e717_paid lin3e718_law lin3e718_object lin3e718_paid lin3e719_init lin3e719_rewind lin3e786_fields lin3e787_seed lin3e787_visit lin3e93_sweep lin3e9_unit lin3f16_older lin3f17_item lin3f17_row lin3f18_sweep lin3f20_seed lin3f79_base lin3f80_f17_row.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e35_kap lin3e38_lvl lin3e108_l1 lin3e714_reserve lin3e714_train lin3e717_paid lin3e717_lean lin3e718_object lin3e718_law lin3e718_paid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero lin3e695_drop lin3e716_rear lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e695_law lin3e695_base lin3e719_rewind lin3e719_init lin3e787_seed lin3e787_visit lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3e786_fields lin3f16_older lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker lastTurn.
From L3 Require Import lin3f18_sweep.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e108_l1 lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e525_tick lin3e573_order lin3e659_bound lin3e663_drift lin3e669_origin lin3e671_law lin3e714_reserve lin3e714_train lin3e716_rear lin3e717_paid lin3e717_lean lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e695_base lin3e259_index lin3e663_rate lin3e664_head lin3e695_law lin3e718_law lin3e718_paid lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e717_lean lin3e718_object lin3e718_paid lin3e719_rewind lin3f16_older lin3f17_item lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3f17_row lin3f80_f17_row lin3e787_seed lin3e787_visit lin3e719_init.
Definition tightAtC k u m : Prop :=
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in
 (tollL (upperP k)<=valueAt d r u h)%Z /\ h=m \/ (valueAt d r u h<tollL (upperP k))%Z /\ S h=m.
Local Lemma trail_glue a gs T : trailRuns [a] (trailRuns gs T)=trailRuns (a::gs) T.
Proof. reflexivity. Qed.
Lemma strip_last_c mg k u m q s :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 (1<=mg)%Z -> 7<=k -> rootDate k<=u -> 0<h ->
 h<m \/ (h=m /\ (tollL P<=valueAt d r u h)%Z) ->
 canKeep d r u m -> validMarks k u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 rowAt mg P false q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  (rowAt mg P false (q+P+3+(m-h)) 3 e \/
   tightAtC k u m /\ margin mg (p4 P) KV 0 (S (q+P+3+(m-h))) 3 e) /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros d r h P R K U H Alt Keep G Q V A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 destruct (Z_le_gt_dec (tollL P) (valueAt d r u h)) as [Pay|Lean].
 - assert (Cost:Z.leb (tollL (dP d)) (valueAt d r u h)=true) by (apply Z.leb_le;exact Pay).
   destruct (Nat.lt_ge_cases h m) as [Lt|Ge].
   + destruct (strip_paid_c mg false k u m q s R K U H Lt G Q V Pay A) as (obj & len & e & Run & M & I).
     rewrite Nat.add_0_r in M.
     exists obj,len,e. split;[exact Run|]. split;[left;exact M|].
     intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
   + assert (Em:h=m) by (destruct Alt as [J|[J _]];lia).
     pose proof (paid_end k u (q+P+1) K U H ltac:(fold P;lia) Pay) as E.
     destruct (lin3f17_item.paid_train mg _ _ R (rowK_ok false) P q s L Q ltac:(lia) A) as (a & Tr & Va).
     destruct (lin3f20_seed.unit_alone mg P false s a _ _ (q+P+1) R L ltac:(lia) ltac:(lia) E Tr Va) as (v & O & M).
     do 2 eexists. exists v. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
     split;[right;split;[left;exact (conj Pay Em)|]|].
     * replace (S (q+P+3+(m-h))) with (3+(q+P+1)) by lia. exact M.
     * intro B. unfold putRear. fold h. rewrite Cost.
       destruct (remaining_marks k u m h G) as [Len _]. fold d r in Len.
       unfold remainderAt. rewrite (proj1 (length_zero_iff_nil _) ltac:(rewrite Len;lia)).
       unfold paidRear. fold P. rewrite (view_unit [sixGap P] P _ (trailRuns [] B) ltac:(lia)). reflexivity.
 - assert (Cost2:(valueAt d r u h<tollL P)%Z) by lia.
   assert (Cost:Z.leb (tollL (dP d)) (valueAt d r u h)=false) by (apply Z.leb_gt;exact Cost2).
   assert (Lt:h<m) by (destruct Alt as [J|[_ J]];lia).
   destruct Keep as (_ & _ & F & X & _).
   pose proof (proj2 (aligned_drop d _ (root_lined k K) X (conj F Cost2))) as D.
   destruct (remaining_marks k u m (S h) G) as [Len T]. fold d r in Len,T.
   destruct (Nat.eq_dec (S h) m) as [Em|Ne].
   + set (p:=fall d (valueAt d r u h)) in *. set (x:=valueAt d r u h) in *.
     assert (E:(AP P<x<tollL P)%Z) by exact (conj F Cost2).
     set (j:=P-p-1).
     assert (Fp:1<=p<P) by exact (proj1 D).
     pose proof (lean_middle k u (S (S q+j)) p K U ltac:(fold P;unfold j;lia) (proj2 E) D) as Gm.
     destruct (lean_end_bounds k u (q+P+2) K U ltac:(fold P;lia) E) as [Z0 Out].
     set (t:=Z.to_N (3*(tollL P-x)+14)).
     assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z).
     { unfold t. fold d r h P x in Z0. lia. }
     assert (Z4:(4<=Z.of_N (t-2)%N)%Z) by (unfold t;lia).
     destruct (lin3f17_item.lean_train mg _ _ R (rowK_ok false) P p q s t L Fp Q ltac:(lia) A Z4 Z1 Gm)
       as (a & Tr & Va).
     fold j in Tr.
     destruct (lin3f20_seed.unit_alone mg P false s a _ _ (q+P+2) R L ltac:(lia) ltac:(lia) Out Tr Va) as (v & O & M).
     do 2 eexists. exists v. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
     split;[right;split;[right;exact (conj Cost2 Em)|]|].
     * replace (S (q+P+3+(m-h))) with (3+(q+P+2)) by lia. exact M.
     * intro B. unfold putRear. fold h x. rewrite Cost. fold p.
       unfold remainderAt. rewrite (proj1 (length_zero_iff_nil _) ltac:(rewrite Len;lia)).
       
 Local Opaque L3.lin3e657_gap.gapAt L3.lin3e573_order.valueAt L3.lin3e227_upper.tollL L3.lin3e270_range.span Z.to_N Z.sub Z.mul.
 unfold lin3e716_rear.leanRear,lin3e672_lean.behindLean,lin3e108_l1.leanRuns.
       change (dP d) with P. fold j. fold x. fold t. rewrite trail_glue.
       match type of Out with endBounds _ _ ?g =>
         change (lin3e12_ret.trRuns (lin3e12_place.dtr p) (lin3e12_ret.endRuns ?h0 (trailRuns [] B)))
           with (runsA p (Some g) (trailRuns [] B)) end.
       rewrite (view_unit (sixGap P::leanGs p j t) p _ (trailRuns [] B) ltac:(lia)). reflexivity.
   + set (gs:=skipn (S h) (passGaps d r u m)) in *.
     destruct (strip_lean_c mg false k u q s (fall d (valueAt d r u h)) gs R K U ltac:(lia) T Q
       ltac:(fold h P;lia) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
     exists obj,len,e. split;[exact Run|]. split.
     * left. replace (q+P+3+(m-h)) with (q+P+4+length gs+0) by lia. exact M.
     * intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Local Transparent L3.lin3e657_gap.gapAt L3.lin3e573_order.valueAt L3.lin3e227_upper.tollL L3.lin3e270_range.span Z.to_N Z.sub Z.mul.
Lemma saved_shift d r u m t : savedCount d r u m (S t)=savedCount d r (S u) (wideMarker d r u) t.
Proof. destruct t;cbn [savedCount];[rewrite Nat.add_0_r;reflexivity|rewrite Nat.add_succ_r;reflexivity]. Qed.
Lemma rear_shift d r u m t B :
 rearAfter d r u m (S t) B=rearAfter d r (S u) (wideMarker d r u) t (putRear d r u m B).
Proof.
 induction t as [|t IH].
 - cbn [rearAfter savedCount]. rewrite Nat.add_0_r. reflexivity.
 - change (rearAfter d r u m (S (S t)) B) with (putRear d r (u+S t) (savedCount d r u m (S t)) (rearAfter d r u m (S t) B)).
   rewrite IH,saved_shift. cbn [rearAfter]. rewrite Nat.add_succ_r. reflexivity.
Qed.
Theorem root_sweep k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in
 let m:=markerAt 2 C in let h:=wideMarker d r C in
 7<=k -> 0<wideMarker d r q -> rootFirst k C ->
 C<q /\ m<=P0K k /\ 0<h /\ (h<m \/ (h=m /\ (tollL (upperP k)<=valueAt d r C h)%Z)) /\
 canKeep d r C m /\ validMarks k C m /\ sweepable k (S C) h (q-C).
Proof.
 intros C d r q m h K Lm First.
 assert (Case:seedCase k C m) by (left;split;[exact First|split;reflexivity]).
 destruct (seed_keep k C m K Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k K) as [V A].
 assert (Pos:forall a,a<=q-C -> 0<wideMarker d r (C+a)).
 { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (drift d r (C+a) 0 (q-(C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
   replace (C+a+(q-(C+a))) with q in I by lia. lia. }
 pose proof (Pos 0 ltac:(lia)) as P0. rewrite Nat.add_0_r in P0. fold h in P0.
 pose proof (Ready 0) as K0. cbn [savedCount] in K0. rewrite Nat.add_0_r in K0.
 split;[lia|]. split;[unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia|].
 split;[exact P0|]. split.
 { destruct K0 as (_ & Fit & _). unfold lin3e675_zero.fitsRow,pays in Fit. cbv zeta in Fit. fold h in Fit.
   destruct Fit as [X|[X Y]];[left;exact X|].
   destruct (Nat.lt_ge_cases h m) as [Lt|Ge];[left;exact Lt|right]. split;[lia|exact Y]. }
 split;[exact K0|]. split;[exact (initial_marks k K)|].
 intros a J. cbv zeta. fold d r. change h with (wideMarker d r C). rewrite <-(saved_shift d r C m a).
 replace (S C+a) with (C+S a) by lia.
 split;[exact (Pos (S a) ltac:(lia))|]. split;[|split;[exact (Ready (S a))|]].
 - cbn [savedCount]. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (next_bar d r (C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
   change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
   rewrite (Nat.add_succ_r C a) in Z |- *. lia.
 - cbn [savedCount]. rewrite Nat.add_succ_r. exact (previous_valid k (C+a) K).
Qed.
Theorem rewind_root mg k U (f:bool) w s :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let q:=lastTurn k in let P:=upperP k in
 let m:=markerAt 2 C in
 (1<=mg)%Z -> 7<=k -> 0<wideMarker d r q -> rootFirst k C ->
 64<=w -> w+S (q-C)*(P+3)+m+1+(if f then 1 else 0)<=limit P+wideMarker d r q ->
 rowAt mg P f w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  (rowAt mg P false y 3 e \/ tightAtC k C m /\ margin mg (p4 P) KV 0 (S y) 3 e) /\
  y+wideMarker d r q=w+S (q-C)*(P+3)+m+(if f then 1 else 0) /\
  den (lastRear k U) 0inf=obj (den (rootBottom k U) 0inf).
Proof.
 intros C d r q P m R K Lm First Q L A.
 destruct (root_sweep k K Lm First) as (Cq & Mb & H & Alt & Keep & G & Sw). fold C d r q m in Cq,Mb,H,Alt,Keep,G,Sw.
 set (h:=wideMarker d r C) in *.
 assert (Sv:savedCount d r (S C) h (q-C)=wideMarker d r q).
 { unfold h. rewrite <-(saved_shift d r C m). cbn [savedCount]. f_equal. lia. }
 assert (Hm:h<=m) by (destruct Alt as [J|[J _]];lia).
 rewrite Nat.mul_succ_l in L.
 destruct (rewind_c mg k (S C) h (q-C) R K ltac:(fold C;lia) Sw f w s Q ltac:(fold d r P;rewrite Sv;lia) A)
   as (o1 & l1 & e1 & y1 & Run1 & Rw & Y & I1). fold d r P in Rw,Y,I1. rewrite Sv in Y.
 assert (F1:(match q-C with 0=>f | S _=>false end)=false) by (destruct (q-C) eqn:E;[lia|reflexivity]).
 rewrite F1 in Rw.
 assert (Y':y1+wideMarker d r q=w+(q-C)*(P+3)+h+(if f then 1 else 0)) by (destruct (q-C) eqn:E;[lia|exact Y]).
 clear Y.
 assert (Lb:wideMarker d r q<=h).
 { assert (W:forall t,sweepable k (S C) h t -> savedCount d r (S C) h t<=h).
   { induction t as [|t IH];intro S0;[exact (le_n _)|].
     pose proof (proj1 (proj2 (S0 t ltac:(lia)))) as X. fold d r in X.
     specialize (IH (fun a J=>S0 a ltac:(lia))). cbn [savedCount]. lia. }
   rewrite <-Sv. exact (W _ Sw). }
 destruct (strip_last_c mg k C m y1 e1 R K (le_n _) H Alt Keep G ltac:(lia) ltac:(fold d r h P;lia) Rw)
   as (o2 & l2 & e2 & Run2 & End & I2). fold d r h P in End,I2.
 exists (fun x=>o1 (o2 x)),(l1+l2),e2,(y1+P+3+(m-h)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[rewrite Nat.mul_succ_l;lia|].
 assert (Seed:seedAt k U=(C,m,rootBottom k U)).
 { unfold seedAt. cbv zeta. fold C m. destruct (first_dec k C) as [X|NF];[reflexivity|contradiction]. }
 unfold lastRear. rewrite Seed. fold q d r. rewrite rear_shift. fold h. rewrite I1,I2. reflexivity.
Qed.
