(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e229_to_e549_four e239_to_e506_start e259_to_i38_budget e267_to_e581_range
 e26_to_e485_digits e27_to_e38_up e27_to_xv8_fall e313_to_e593_input e318_to_e675_turn.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e678_range.
Import lin3b1_jump lin3e15_ucls lin3e15_cross lin3e108_end.
Local Opaque UKg lin3e9_unit.AP LpN.
Definition startBand cl K :=
 (2*Z.of_N (LpN K)+6-Z.of_N (ub cl)-uD cl)%Z.
Definition endBand cl K := (UKg K-Z.of_N (RloG cl K))%Z.
Lemma band_range cl K D :
 1<=K ->
 (RangeZG cl K (UKg K-D) <->
  (startBand cl K<=D<=endBand cl K /\ D<startBand cl K+2*4^Z.of_nat (S K))%Z).
Proof.
 intro H. pose proof (AP_UKg K H). unfold RangeZG,startBand,endBand. lia.
Qed.
End lin3e678_range.

Module lin3e678_band.
Import lin3s7_blk lin3e9_inv lin3e15_ucls lin3e15_cross lin3e108_end lin3e678_range.
Local Opaque UKg lin3e9_unit.AP lin3b1_jump.LpN.
Lemma separate_exact cl K :
 1<=K ->
 (startBand cl (S K)-endBand cl K =
   11*Z.of_nat K+118+Z.of_N (lin3e9_inv.kap K)-uD cl)%Z.
Proof.
 intro J. unfold startBand,endBand,RloG. rewrite (UKg_gen K J), LpN_S. lia.
Qed.
End lin3e678_band.

Module lin3e678_scale.
Import lin3e15_ucls lin3e15_cross lin3e35_hcr lin3e678_range.
Local Opaque lin3e108_end.UKg lin3e9_unit.AP lin3b1_jump.LpN endBand.
Definition scaleInput cl D := (3*(D+Z.of_N (ub cl)+uD cl)-16)%Z.
Definition dropScale cl D := Z.to_nat ((Z.log2 (scaleInput cl D)-3)/2).
Lemma band_power cl K D :
 let g:=scaleInput cl D in
 ((startBand cl K<=D)%Z <-> (2^(2*Z.of_nat K+3)<=g)%Z).
Proof.
 intros g. unfold g,scaleInput,startBand.
 replace (2*Z.of_nat K+3)%Z with (2*Z.of_nat (S K)+1)%Z by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^2)%Z with 4%Z.
 rewrite pow4_L. change (2^1)%Z with 2%Z. lia.
Qed.
Lemma scale_at cl D K :
 (startBand cl K<=D<startBand cl (S K))%Z -> dropScale cl D=K.
Proof.
 intro L. set (g:=scaleInput cl D).
 assert (A:(2^(2*Z.of_nat K+3)<=g)%Z) by exact (proj1 (band_power cl K D) (proj1 L)).
 assert (B:(g<2^(2*Z.of_nat (S K)+3))%Z).
 { destruct (Z_lt_ge_dec g (2^(2*Z.of_nat (S K)+3))) as [Y|Y];[exact Y|].
   pose proof (proj2 (band_power cl (S K) D) (Z.ge_le _ _ Y)). lia. }
 assert (G:(0<g)%Z) by (pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat K+3) ltac:(lia) ltac:(lia));lia).
 apply Z.log2_le_pow2 in A;[|exact G]. apply Z.log2_lt_pow2 in B;[|exact G].
 unfold dropScale. fold g. lia.
Qed.
End lin3e678_scale.

Module lin3e695_band.
Import lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e35_cst lin3e108_end lin3e35_kap lin3e35_hcr lin3e678_range
 lin3e678_band lin3e678_scale lin3e269_low.
Local Opaque UKg AP LpN endBand startBand lin3e9_inv.kap.
Definition clearDigit cl P h x :=
 let Y:=((AP P+uD cl-(x-Z.of_N (ub cl))) mod mZ h)%Z in
 (3*Y+16<mZ h /\ Y+14*Z.of_nat P+118<=mZ h)%Z.
Local Transparent startBand.
Lemma same_start cl P h x j :
 1<=P -> h<=j -> j<=P ->
 ((UKg P-x-startBand cl j) mod mZ h =
 (AP P+uD cl-(x-Z.of_N (ub cl))) mod mZ h)%Z.
Proof.
 intros B H J. destruct (LpN_diff j (P-j)) as [a L].
 replace (j+(P-j)) with P in L by lia.
 destruct (width_div h j H) as [b E].
 change (4^Z.of_nat (S j)=b*mZ h)%Z in E. rewrite E in L.
 pose proof (AP_UKg P B) as U. unfold startBand.
 replace (UKg P-x-(2*Z.of_N (LpN j)+6-Z.of_N (ub cl)-uD cl))%Z
  with (AP P+uD cl-(x-Z.of_N (ub cl))+2*(a*b)*mZ h)%Z
   by (rewrite <-Z.mul_assoc,<-Z.mul_assoc;lia).
 rewrite Z_mod_plus_full. reflexivity.
Qed.
Lemma below_first cl P h x :
 1<=h -> h<=P -> (0<=uD cl)%Z -> (x<UKg P)%Z -> clearDigit cl P h x ->
 (startBand cl h<=UKg P-x)%Z.
Proof.
 intros H J U X [Y _]. rewrite <-(same_start cl P h x h ltac:(lia) ltac:(lia) J) in Y.
 set (v:=(UKg P-x-startBand cl h)%Z) in *.
 pose proof (mZ_pos h) as M. pose proof (Z.div_mod v (mZ h) ltac:(lia)) as E.
 assert (G:(-2*mZ h-16<3*v)%Z).
 { unfold v,startBand.
   pose proof (pow4_L h). unfold mZ.
   pose proof (N2Z.is_nonneg (ub cl)). lia. }
 assert (N:(0<=v/mZ h)%Z).
 { destruct (Z_lt_ge_dec (v/mZ h) 0) as [T|T];[|lia].
   pose proof (Z.mul_le_mono_nonneg_l (v/mZ h) (-1) (mZ h) (Z.lt_le_incl _ _ M) ltac:(lia)). lia. }
 pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ M) N).
 pose proof (Z.mod_pos_bound v (mZ h) M). unfold v in *. lia.
Qed.
Local Opaque startBand.
Lemma inside_gap cl P h x K :
 1<=h -> h<=K -> K<P -> (0<=uD cl)%Z -> clearDigit cl P h x ->
 (UKg P-x<startBand cl (S K))%Z ->
 (UKg P-x<=endBand cl K)%Z.
Proof.
 intros H L J U [_ Y] B. rewrite <-(same_start cl P h x (S K) ltac:(lia) ltac:(lia) J) in Y.
 pose proof (separate_exact cl K ltac:(lia)) as C.
 rewrite kap_kapG in C. pose proof (kapG_le 3 K).
 set (v:=(UKg P-x-startBand cl (S K))%Z) in *.
 pose proof (mZ_pos h) as M. pose proof (Z.div_mod v (mZ h) ltac:(lia)) as E.
 assert (N:(v/mZ h<= -1)%Z).
 { destruct (Z_lt_ge_dec (v/mZ h) 0) as [T|T];[lia|].
   pose proof (Z.mul_nonneg_nonneg _ _ (Z.lt_le_incl _ _ M) (Z.ge_le _ _ T)).
   pose proof (Z.mod_pos_bound v (mZ h) M). unfold v in *. lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ M) N).
 unfold v in *. lia.
Qed.
Lemma pick_interval cl D h P :
 h<=P -> (startBand cl h<=D<startBand cl P)%Z ->
 let j:=dropScale cl D in
 h<=j<P /\ (startBand cl j<=D<startBand cl (S j))%Z.
Proof.
 intros L. induction L as [|P L IH];intros [H B] j;[lia|].
 destruct (Z_lt_ge_dec D (startBand cl P)) as [A|A].
 - destruct (IH (conj H A)) as [I J]. split;[unfold j;lia|exact J].
 - pose proof (conj (Z.ge_le _ _ A) B) as U. unfold j. rewrite (scale_at cl D P U).
   split;[lia|exact U].
Qed.
Local Transparent startBand.
Theorem clear_landing cl P h x :
 let D:=(UKg P-x)%Z in let j:=dropScale cl D in
 1<=h<=P -> (0<=uD cl)%Z -> clearDigit cl P h x ->
 (AP P+uD cl+Z.of_N (ub cl)<x<UKg P)%Z ->
 h<=j<P /\ RangeZG cl j (UKg j-D).
Proof.
 intros D j [H L] C Y [A B].
 assert (E:(D<startBand cl P)%Z) by
    (pose proof (AP_UKg P ltac:(lia));unfold D,startBand;lia).
 destruct (pick_interval cl D h P L (conj (below_first cl P h x H L C B Y) E))
   as [J [V W]]. fold j in J,V,W. split;[exact J|].
 apply (proj2 (band_range cl j D ltac:(lia))).
 split;[exact (conj V (inside_gap cl P h x j H (proj1 J) (proj2 J) C Y W))|].
 unfold startBand in W |- *. rewrite LpN_S in W. rewrite pow4_L. lia.
Qed.
End lin3e695_band.

Module lin3e695_drop.
Import lin3e227_upper lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e108_end lin3e41_tow lin3e316_wide lin3e675_drop lin3e678_scale
 lin3e269_middle lin3e270_range lin3e695_band.
Local Opaque UKg AP lin3b1_jump.LpN lin3e678_range.endBand lin3e678_range.startBand lin3e9_inv.kap mZ dropScale dropAt.
Definition linedUp d :=
 let P:=dP d in let h:=dh d in
 wide d /\ 1<=h /\ exists T q,
 room P h T /\ (AP P-(dc d-3)=T+q*mZ h)%Z.
Lemma digit_bound d :
 wide d -> (Z.of_N (ub (dcl d))<=3)%Z.
Proof.
 intros (_ & _ & _ & W).
 unfold WokG in W. cbv zeta in W.
 do 3 (apply andb_prop in W as [W _]).
 apply andb_prop in W as [_ W]. apply Z.eqb_eq in W.
 pose proof (Z.mod_pos_bound (dc d) 4 ltac:(lia)). lia.
Qed.
Local Opaque WokG.
Lemma lined_residue d x :
 let P:=dP d in let cl:=dcl d in let h:=dh d in
 linedUp d -> (x mod mZ h=dc d)%Z -> (AP P<x)%Z ->
 clearDigit cl P h x /\ (AP P+uD cl+Z.of_N (ub cl)<x)%Z.
Proof.
 intros P cl h (W & B & T & q & (S0 & Z0 & L & U) & E) X G.
 pose proof (digit_bound d W) as F. destruct W as [R [_ [A _]]].
 pose proof (proj1 R) as N. fold P cl h in S0,Z0,L,U,E,F,A,N.
 pose proof (mZ_4 h) as M. unfold powZ in Z0,U. pose proof (mZ_pos h) as H.
 pose proof (N2Z.is_nonneg (ub cl)) as D.
 pose proof (Z.div_mod x (mZ h) ltac:(lia)) as V.
 set (c:=(q-x/mZ h)%Z).
 assert (J:(AP P+uD cl-(x-Z.of_N (ub cl))=
    T-3+uD cl+Z.of_N (ub cl)+c*mZ h)%Z).
 { unfold c. rewrite Z.mul_sub_distr_r, (Z.mul_comm (_ / _)). lia. }
 assert (I:(0<T-3+uD cl+Z.of_N (ub cl)<mZ h)%Z) by lia.
 split.
 - unfold clearDigit. rewrite J,Z_mod_plus_full,Z.mod_small by lia. lia.
 - destruct (Z_lt_ge_dec c 0) as [Q|Q].
   + pose proof (Z.mul_le_mono_nonneg_r c (-1) (mZ h) ltac:(lia) ltac:(lia)). lia.
   + pose proof (Z.mul_nonneg_nonneg c (mZ h) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem aligned_drop d x :
 let P:=dP d in let K:=dropScale (dcl d) (UKg P-x) in
 linedUp d -> (x mod mZ (dh d)=dc d)%Z ->
 (AP P<x<tollL P)%Z -> dh d<=K<P /\ dropAt d x K.
Proof.
 intros P K L X [A B]. destruct (lined_residue d x L X A) as [C Q].
 destruct L as [W [H [T [q [[J _] _]]]]].
 unfold tollL in B. rewrite <-UKg_C in B. fold P in C,Q,J.
 destruct (clear_landing (dcl d) P (dh d) x ltac:(lia)
    (proj1 (proj1 (proj2 (proj2 W)))) C (conj Q B)) as [U E].
 fold K in U,E. split;[exact U|]. apply wide_drop;[exact W|].
 split;[fold P;lia|]. split;[lia|]. split;[exact X|].
 unfold tollL. rewrite <-!UKg_C. fold P.
 replace (x-UKg P+UKg K)%Z with (UKg K-(UKg P-x))%Z by lia. exact E.
Qed.
End lin3e695_drop.

Module lin3e716_rear.
Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e108_end lin3e227_upper lin3e323_base lin3e525_tick lin3e530_ledger lin3e573_order lin3e594_prefix
 lin3e659_bound lin3e661_place lin3e664_solid lin3e672_lean lin3e678_scale.
Local Opaque wideMarker valueAt dropScale tollL.
Definition kept d r u m R w B :=
 intact d r u m /\ runsZ (dP d) w R=trailRuns (passGaps d r u m) B.
Definition remainderAt d r u m j B :=
 trailRuns (skipn j (passGaps d r u m)) B.
Lemma cut_kept d r u m R w B j :
 kept d r u m R w B -> j<=m ->
 runsZ (dP d) w R=runsZ (dP d) [(passGaps d r u j,None,None)]
   (remainderAt d r u m j B).
Proof.
 intros [I E] J. unfold remainderAt. rewrite E. cbn [runsZ runsA runsB].
 rewrite <-(proj2 (take_intact _ _ _ _ _ J I)),<-split_trail,firstn_skipn. reflexivity.
Qed.
Definition paidRear d r u h B :=
 let P:=dP d in
 trailRuns [sixGap P] (runsA P (Some (Z.to_N (valueAt d r u h-tollL P))) B).
Definition leanRear d r u h K B :=
 trailRuns [sixGap (dP d)] (behindLean d r u h K B).
Local Transparent valueAt.
Lemma keep_paid d r u h R :
 intact d r (S u) h ->
 kept d r (S u) h R [installed d r u h] (paidRear d r u h R).
Proof.
 intro I. split;[exact I|]. unfold installed,passGaps,saved,ledger,tagged,paidRear.
 replace (S u-1) with u by lia. cbn [lvOf runsZ]. rewrite split_trail. reflexivity.
Qed.
Lemma keep_lean d r u h K R :
 intact d r (S u) h ->
 kept d r (S u) h (behindLean d r u h K R) (afterLean d r u h)
   (leanRear d r u h K R).
Proof.
 intro I. split;[exact I|]. unfold afterLean. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
Definition fall d x := dropScale (dcl d) (UKg (dP d)-x).
Definition putRear d r u m B :=
 let h:=wideMarker d r u in let x:=valueAt d r u h in
 if Z.leb (tollL (dP d)) x then paidRear d r u h (remainderAt d r u m h B)
 else leanRear d r u h (fall d x) (remainderAt d r u m (S h) B).
End lin3e716_rear.
