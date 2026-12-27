(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e101_to_e121_lev e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path
 e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e232_to_e493_land
 e239_to_e506_start e259_to_i38_budget e267_to_e581_range e30_to_e40_chk e318_to_e675_turn e33_to_e115_p10 e343_to_e695_law e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear
 e679_to_e695_base e697_to_h22_four e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo e774_to_xf2_cut e84_to_e714_step e84_to_zq_form
 f11_to_f80_f12_child f14_to_v07_marg f15_to_w59_price f17_to_h93_rows i05_to_w59_pinchs i47_to_v14_pinchs v04_band_to_bsite.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w14_rewind.
Import lin3e675_zero lin3e699_guard lin3e699_bound lin3e696_room lin3e786_fields lin3f18_sweep lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap
 lin3e38_lvl lin3e41_tow lin3e108_l1 lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e525_tick lin3e573_order lin3e659_bound
 lin3e663_drift lin3e669_origin lin3e671_law lin3e714_reserve lin3e714_train lin3e716_rear lin3e717_paid lin3e594_prefix lin3e716_iter lin3e695_drop
 lin3e695_base lin3e259_index lin3e663_rate lin3e664_head lin3e695_law lin3e718_law lin3e717_lean lin3e718_object lin3e718_paid lin3e719_rewind
 lin3f16_older lin3f17_item lin3e93_sweep lin3f17_row lin3f80_f17_row lin3e787_seed lin3e787_visit lin3e719_init.
Local Opaque lastTurn lin3e27_geo.lam2 rootDate valueAt wideMarker.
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
     pose proof (paid_end k u (q+P+1) (PeanoNat.Nat.lt_le_incl _ _ K) U H ltac:(fold P;lia) Pay) as E.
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
   pose proof (proj2 (aligned_drop d _ (root_lined k (PeanoNat.Nat.lt_le_incl _ _ K)) X (conj F Cost2))) as D.
   destruct (remaining_marks k u m (S h) G) as [Len T]. fold d r in Len,T.
   destruct (Nat.eq_dec (S h) m) as [Em|Ne].
   + set (p:=fall d (valueAt d r u h)) in *. set (x:=valueAt d r u h) in *.
     assert (E:(AP P<x<tollL P)%Z) by exact (conj F Cost2).
     set (j:=P-p-1).
     assert (Fp:1<=p<P) by exact (proj1 D).
     pose proof (lean_middle k u (S (S q+j)) p (PeanoNat.Nat.lt_le_incl _ _ K) U ltac:(fold P;unfold j;lia) (proj2 E) D) as Gm.
     destruct (lean_end_bounds k u (q+P+2) K U ltac:(fold P;lia) E) as [Z0 Out].
     set (t:=Z.to_N (3*(tollL P-x)+14)).
     assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z).
     { unfold t. fold d r h P x in Z0. lia. }
     assert (Z4:(4<=Z.of_N (t-2)%N)%Z) by (unfold t;(clear - E Em Fp Lean P h p t x;lia)).
     destruct (lin3f17_item.lean_train mg _ _ R (rowK_ok false) P p q s t L Fp Q ltac:(lia) A Z4 Z1 Gm)
       as (a & Tr & Va).
     fold j in Tr.
     destruct (lin3f20_seed.unit_alone mg P false s a _ _ (q+P+2) R L ltac:(clear - Em Fp L Lean P Q Z4 h p t x;lia) ltac:(clear - Em Fp Lean P V Z4 h p t x;lia) Out Tr Va) as (v & O & M).
     do 2 eexists. exists v. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|].
     split;[right;split;[right;exact (conj Cost2 Em)|]|].
     * replace (S (q+P+3+(m-h))) with (3+(q+P+2)) by lia. exact M.
     * intro B. unfold putRear. fold h x. rewrite Cost. fold p.
       unfold remainderAt. rewrite (proj1 (length_zero_iff_nil _) ltac:(rewrite Len;(clear - Em Fp Lean P Z4 h p t x;lia))).
Local Opaque lin3e657_gap.gapAt lin3e573_order.valueAt lin3e227_upper.tollL lin3e270_range.span Z.to_N Z.sub Z.mul.
unfold lin3e716_rear.leanRear,lin3e672_lean.behindLean,lin3e108_l1.leanRuns.
       change (dP d) with P. fold j. fold x. fold t. rewrite trail_glue.
       match type of Out with endBounds _ _ ?g =>
         change (lin3e12_ret.trRuns (lin3e12_place.dtr p) (lin3e12_ret.endRuns ?h0 (trailRuns [] B)))
           with (runsA p (Some g) (trailRuns [] B)) end.
       rewrite (view_unit (sixGap P::leanGs p j t) p _ (trailRuns [] B) ltac:(clear - Fp P p;lia)). reflexivity.
   + set (gs:=skipn (S h) (passGaps d r u m)) in *.
     destruct (strip_lean_c mg false k u q s (fall d (valueAt d r u h)) gs R K U ltac:(lia) T Q
       ltac:(fold h P;lia) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
     exists obj,len,e. split;[exact Run|]. split.
     * left. replace (q+P+3+(m-h)) with (q+P+4+length gs+0) by lia. exact M.
     * intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Local Transparent lin3e657_gap.gapAt lin3e573_order.valueAt lin3e227_upper.tollL lin3e270_range.span Z.to_N Z.sub Z.mul.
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
 destruct (seed_keep k C m (PeanoNat.Nat.lt_le_incl _ _ K) Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (room_past k C (PeanoNat.Nat.lt_le_incl _ _ K) F) as Rm. pose proof (proj1 (turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K))) as Ts. fold q in Ts.
 pose proof (last_small k) as Ls. fold q in Ls.
 destruct (bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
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
 split;[exact K0|]. split;[exact (initial_marks k (PeanoNat.Nat.lt_le_incl _ _ K))|].
 intros a J. cbv zeta. fold d r. change h with (wideMarker d r C). rewrite <-(saved_shift d r C m a).
 replace (S C+a) with (C+S a) by lia.
 split;[exact (Pos (S a) ltac:(lia))|]. split;[|split;[exact (Ready (S a))|]].
 - cbn [savedCount]. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (next_bar d r (C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
   change (retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(lia)) as Z.
   rewrite (Nat.add_succ_r C a) in Z |- *. lia.
 - cbn [savedCount]. rewrite Nat.add_succ_r. exact (previous_valid k (C+a) (PeanoNat.Nat.lt_le_incl _ _ K)).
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
 split;[rewrite Nat.mul_succ_l;(clear - Alt C Cq P Y' d h m q r;lia)|].
 assert (Seed:seedAt k U=(C,m,rootBottom k U)).
 { unfold seedAt. cbv zeta. fold C m. destruct (first_dec k C) as [X|NF];[reflexivity|contradiction]. }
 unfold lastRear. rewrite Seed. fold q d r. rewrite rear_shift. fold h. rewrite I1,I2. reflexivity.
Qed.
End lin3w14_rewind.

Module lin3x04_exits.
Import List lin3e221_loop lin3b2_rle lin3e20_zone lin3e712_rest lin3e37_lean lin3e108_l1s lin3e220_choice lin3e223_token lin3e223_place lin3e35_kap
 lin3e700_space lin3e787_stop lin3f01_enter lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard
 lin3e112_join lin3f10_guard lin3e714_reserve lin3e707_cost lin3e213_train lin3e216_room lin3e136_foldv lin3e731_render lin3e17_law lin3e714_train
 lin3e707_token lin3f11_child lin3e93_sweep lin3x04_pass.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Definition trailExit n mode (hh cb:nat) : Prop :=
 let k:=level n in let q:=lastTurn k in
 forall rear h a t g R Fb,
  tailData n q rear mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\ exists e w c x obj len,
   lin3f79_base.StepOKL (scE (S n) Fb) obj len e /\ exitAt x 18 (p4 (upperP k)) w c e /\ (c=3 \/ x=XK /\ c=5) /\
   turnsLeft (S n) h*(PK k+3)+cb+1<=w<=turnsLeft (S n) h*(PK k+3)+cb+2+P0K k /\
   incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
    =obj (den (trailRuns (previousGaps k q) rear) 0inf).
Theorem merge_exit n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3v04_band.fullBand k q -> 4<=turnsLeft (S n) (20+4*q) ->
 trailExit n MergeTwo (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 B U4. unfold trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 set (p:=2*PK k+3).
 pose proof (lin3e787_stop.stop_exact k q (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl) as Test. rewrite (lin3v04_band.full_stop _ _ B) in Test.
 pose proof (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room. fold k q in Room.
 pose proof (last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 destruct (turn_facts n q Room) as (_ & J & _).
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (lin3v08_full.merge_price n q s mm (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl B Test CD) as ((Rg & Cg & Bc & Cr) & Res).
 cbv zeta in Res. fold k in Rg,Cg,Bc,Cr,Res.
 pose proof Test as Test0. cbv beta iota zeta delta [stopSpec] in Test0.
 destruct Test0 as (_ & En & Bad).
 rewrite J in HR,Hg,Rg,Cg,Bc,Cr,Res.
 set (i:=20+8*(q+2)) in *. set (d:=3+2*(q+2)) in *.
 set (w:=lowerGap k i d (bigToken s mm)) in *.
 set (cr:=N.of_nat (residueM k (i+2) (2+S d) w)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 assert (Eh:h=18+4*q+2) by lia. assert (Eh2:h=20+4*q) by (clear - Eh Hh q; lia). subst t. rewrite <-Hg in Rg,Cg.
 rewrite <-Eh2 in U4.
 destruct (lin3v04_series.merge_series n q g Room Room2 En Bad Pay) as (Ser & U1 & Sm & A4 & Xa & N0).
 fold k in Ser. fold d in Ser,Sm. rewrite <-Eh in Ser,Sm. rewrite <-Ea in Ser.
 set (u:=turnsLeft (S n) h) in *. set (b:=lastSide false u).
 destruct (child_entered n h a (S d) g R Fb K7 K4 Ser ltac:(clear - d;lia) U4 Sm Pay Cg)
   as (e & w0 & c & obj & len & Run & Mg & Cc & Sz & I).
 fold k u b in Run,Mg,Cc,Sz,I. rewrite Rg in Cc.
 assert (HI:den R 0inf=itemV (Bword (PK k) cr) (den O 0inf)).
 { rewrite HR. unfold cr. rewrite <-lin3f15_child.older_item,lin3f01_enter.older_runs. reflexivity. }
 pose proof (count_small n) as Cs. fold k in Cs.
 assert (K:3<=k) by lia.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKe:PK k=2*P0K k+2) by reflexivity.
 assert (UPe:upperP k=4*PK k+8) by (unfold upperP,Pnx;(clear - k;lia)).
 assert (Ub:u<=P0K k) by (clear - Big Cs Hh Sm d k q u; lia). assert (Tb:S d<=P0K k) by (clear - Big Cs Room2 d k q; lia).
 assert (Mu:u*(PK k+3)<=P0K k*(2*P0K k+5)).
 { rewrite PKe. pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) Ub). (clear - H k u; lia). }
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Sq:211*P0K k<=P0K k*P0K k) by (apply Nat.mul_le_mono_r;(clear - Big k; lia)).
 assert (Mv:P0K k*(2*P0K k+5)=2*(P0K k*P0K k)+5*P0K k) by (clear - k;lia).
 assert (Lim:w0+p+1<=lin3e714_train.limit (upperP k)).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r,UPe. unfold p. rewrite PKe in *. clear -Sz Mu Mv Tb Sq. destruct b;nia. }
 assert (Qc:w0+p+1<=(4*P0K k+16)^2).
 { rewrite Nat.pow_2_r. unfold p. rewrite PKe in *. clear -Sz Mu Mv Tb Sq. destruct b;nia. }
 pose proof (small_cost (P0K k) w0 ltac:((clear - Big k; lia)) ltac:((clear - Big PKe Qc k p; lia))) as V0.
 pose proof (small_cost (P0K k) (w0+p) ltac:((clear - Big k; lia)) ltac:(clear - Qc k p;lia)) as V1.
 pose proof (small_cost (P0K k) (w0+p+1) ltac:((clear - Big k; lia)) ltac:((clear - Qc k p; lia))) as V2.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p;(clear - Big PKe k; lia))) as Cp.
 pose proof (compare_p4 p (upperP k) ltac:(unfold p;(clear - Big PKe UPe k; lia))) as Cu.
 destruct Cr as (Clo & Chi). change (2*PK k+3) with p in Bc,Clo,Chi,Res.
 assert (Hc:if b then (c=3 \/ c=5) /\ margin 18 (p4 (upperP k)) K1 1 w0 c e
            else c=3 /\ margin 18 (p4 (upperP k)) KE 0 w0 c e).
 { destruct b.
   - split;[destruct Cc as [->|(_ & ->)];[left|right];reflexivity|exact Mg].
   - split;[destruct Cc as [->|(X & _)];[reflexivity|discriminate]|exact Mg]. }
 destruct (frozen_entryM 18 (upperP k) (PK k) b w0 c e cr
   ltac:(unfold rOK;(clear;lia)) ltac:((clear - Big PKe UPe k; lia)) ltac:(fold p;(clear - Big PKe UPe k p; lia)) ltac:(destruct b;(first [clear - Big Cc Hc PKe Sz U4 d k q u; lia | clear - Big PKe Sz U4 d k q u; lia | lia])) ltac:(fold p;exact Lim)
   ltac:(fold p;(clear - B1 Cp Lz V0 k p; lia)) ltac:(fold p;(clear - B1 Cp Cu Lz k p; lia)) Bc ltac:(fold p;(clear - B1 Clo Cp Cu V1 cr k p; lia)) ltac:(fold p;(clear - B1 Chi Clo Cp Cu V2 cr k p; lia)) Hc) as (e2 & E & Mf).
 fold p in Mf. rewrite Res in Mf.
 split;[exact Eh2|].
 exists e2,(if b then w0+p+4 else w0+p+2),3,(if b then XV else XK). do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.vitemVC_okL _ _ _ E))|].
 split;[destruct b;exact Mf|]. split;[left;reflexivity|].
 split;[clear -Sz Tb PKe;unfold p;destruct b;lia|].
 rewrite I,HI. reflexivity.
Qed.
Theorem one_exit n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossOne -> tailArith k q CrossOne -> 4<=turnsLeft (S n) (18+4*q) ->
 trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 Stop Ar U4. unfold trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 pose proof (room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room. fold k q in Room.
 pose proof (last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 pose proof (lin3f16_gates.previous_gates k q (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl (proj1 Room)) as Gt.
 destruct (lin3f16_price.carried_token k _ _ s mm ltac:(lia) Gt CD) as ((T1 & T2) & T3).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s mm)-2)%Z).
 { rewrite Hg. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in T1,T2,T3.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact T3. }
 pose proof (lin3e787_stop.stop_exact k q (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl) as Bad. rewrite Stop in Bad.
 cbv beta iota zeta delta [stopSpec] in Bad.
 pose proof (four_pos (upperP k)) as Fp.
 rewrite <-Hh in U4.
 destruct (lin3v16_one.one_series n q g Room Room2 Gt Bad Ar Pay) as (Ser & U1 & Sm & A4 & Xa & N0).
 fold k in Ser. set (d:=3+2*(q+2)) in *. rewrite <-Hh in Ser,Sm. rewrite <-Ea in Ser.
 set (u:=turnsLeft (S n) h) in *. set (b:=lastSide false u). subst t.
 destruct (child_entered n h a d g R Fb K7 K4 Ser ltac:(unfold d;clear;lia) U4 Sm Pay ltac:(fold k;clear -T2 Fp;lia))
   as (e & w0 & c & obj & len & Run & Mg & Cc & Sz & I).
 fold k u b in Run,Mg,Cc,Sz,I. rewrite Rg in Cc.
 pose proof (count_small n) as Cs. fold k in Cs.
 split;[exact Hh|].
 exists e,w0,c,(if b then XK else XE),obj,len.
 split;[exact Run|]. split;[destruct b;exact Mg|].
 split;[destruct Cc as [->|(X & ->)];[left;reflexivity|right;rewrite X;split;reflexivity]|].
 split;[destruct b;(clear - Cs Room2 Sz d k q u;lia)|].
 rewrite I,HR. reflexivity.
Qed.
End lin3x04_exits.
