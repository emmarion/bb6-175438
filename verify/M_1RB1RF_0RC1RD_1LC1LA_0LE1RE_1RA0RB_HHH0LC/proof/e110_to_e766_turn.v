(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d0_to_e18_cycle e108_to_xv8_fall e15_to_e17_bval e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up
 e311_to_e525_entry e318_to_i23_rows e39_to_w48_pow e494_to_h10_route e516_to_e581_gate e678_to_e695_band e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e695_drop.
Import Individual62 lin3e227_upper lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e108_end lin3e41_tow lin3e316_wide lin3e675_drop
 lin3e678_scale lin3e269_middle lin3e270_range lin3e695_band.
Local Opaque UKg AP mZ dropScale dropAt.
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
 pose proof (mZ_4 h) as M. unfold powZ in Z0,U.
 set (c:=(q-x/mZ h)%Z).
 assert (J:(AP P+uD cl-(x-Z.of_N (ub cl))=
    T-3+uD cl+Z.of_N (ub cl)+c*mZ h)%Z).
 { unfold c. rewrite Z.mul_sub_distr_r, (Z.mul_comm (_ / _)). lia. }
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

Module lin3e110_c0.
Import Znumtheory Zpow_facts.
Local Open Scope Z_scope.
Lemma odd_cancel (q x : Z) (k : nat) : Z.odd q = true -> (q * x) mod 4 ^ Z.of_nat k = 0 -> x mod 4 ^ Z.of_nat k = 0.
Proof.
  intros Hq H.
  apply Z.mod_divide in H; [|lia]. apply Z.mod_divide; [lia|].
  apply (Znumtheory.Gauss _ q); [exact H|].
  replace 4 with (2 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia.
  apply Znumtheory.rel_prime_sym. apply Zpow_facts.rel_prime_Zpower_r; [lia|].
  apply Znumtheory.rel_prime_sym. apply Znumtheory.prime_rel_prime; [exact Znumtheory.prime_2|].
  intros [t Et]. rewrite Et in Hq. rewrite Z.odd_mul in Hq. cbn in Hq. rewrite andb_false_r in Hq. discriminate.
Qed.
End lin3e110_c0.

Module lin3e579_class.
Import lin3e9_inv lin3e27_geo lin3e41_tow lin3e110_c0 lin3e495_odd lin3e555_order lin3e573_order.
Local Open Scope Z_scope.
Definition compatible d :=
 Z.Even (dlam d) /\ (0<=dc d<mZ (dh d)) /\ capital d (dc d) mod mZ (dh d)=0.
Lemma congruent_mark d x :
 compatible d -> (x mod mZ (dh d)=dc d <-> capital d x mod mZ (dh d)=0).
Proof.
 intros [[b B] [R H]]. set (m:=mZ (dh d)) in *.
 assert (U:0<m) by (unfold m,mZ;apply Z.pow_pos_nonneg;lia).
 replace (capital d x) with ((dlam d-1)*(x-dc d)+capital d (dc d)) by (unfold capital,vL;ring).
 rewrite Z.add_mod,H,Z.add_0_r,Z.mod_mod by lia.
 split.
 - intro A. rewrite Z.mul_mod,(Zminus_mod x (dc d) m),A,(Z.mod_small _ _ R),Z.sub_diag,Zmod_0_l,Z.mul_0_r,Zmod_0_l by lia. reflexivity.
 - intro A. assert (J:Z.odd (dlam d-1)=true) by
     (apply Z.odd_spec;exists (b-1);lia).
   pose proof (odd_cancel _ _ (S (dh d)) J A) as V. change ((x-dc d) mod m=0) in V.
   replace x with (x-dc d+dc d) by ring.
   rewrite Z.add_mod,V,Z.add_0_l,Z.mod_mod,Z.mod_small by lia. reflexivity.
Qed.
Lemma age_iff d r u j :
 LvD d -> compatible d -> (j<=u)%nat ->
 (valueAt d r u j mod mZ (dh d)=dc d <->
  (dlam d^Z.of_nat (u-j)*capital d r) mod mZ (dh d)=0).
Proof.
 intros D C J. rewrite congruent_mark by exact C. rewrite mass_mark by assumption.
 unfold gainAt. rewrite <-Z.mul_assoc.
 split.
 - apply odd_cancel. apply Z.odd_spec,odd_power. exists (2*dlam d-2). unfold muL. ring.
 - intro B. rewrite Z.mul_mod,B,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos (dh d));lia).
   reflexivity.
Qed.
End lin3e579_class.

Module lin3e579_age.
Import lin3e9_inv lin3e41_tow lin3e573_order lin3e579_class.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition enoughAge d r t :=
 ((dlam d^Z.of_nat t*capital d r) mod mZ (dh d)=0)%Z.
Definition alignedScan d r u :=
 forall j,j<=u/2 -> (valueAt d r u j mod mZ (dh d)=dc d)%Z.
Lemma age_grows d r t u :
 t<=u -> enoughAge d r t -> enoughAge d r u.
Proof.
 intros H T. unfold enoughAge in *.
 replace u with (u-t+t) by lia.
 rewrite Nat2Z.inj_add,Z.pow_add_r,<-Z.mul_assoc by lia.
 rewrite Z.mul_mod,T,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos (dh d));lia). reflexivity.
Qed.
Theorem youngest d r u :
 LvD d -> compatible d ->
 (alignedScan d r u <-> enoughAge d r (u-u/2)).
Proof.
 intros D C. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - intro A. exact (proj1 (age_iff d r u (u/2) D C ltac:(lia)) (A _ (le_n _))).
 - intros F j J. apply (proj2 (age_iff d r u j D C ltac:(lia))).
   exact (age_grows d r (u-u/2) (u-j) ltac:(lia) F).
Qed.
End lin3e579_age.

Module lin3e695_turn.
Import List Arith Lia ZArith NArith Individual62 ES_v3 lin3e227_upper lin3e9_inv lin3e41_tow lin3e695_drop lin3e39_inst lin3e573_order lin3e579_age
 lin3e659_bound lin3e663_drift lin3e664_prefix lin3e665_align lin3e675_turn ListNotations.
Local Open Scope nat_scope.
Local Opaque mZ valueAt linedUp.
Definition markedFrom d r u :=
 forall v j,u<=v -> j<=u/2 -> (valueAt d r v j mod mZ (dh d)=dc d)%Z.
Lemma marked_later d r u :
 LvD d -> ((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z ->
 alignedScan d r u -> markedFrom d r u.
Proof.
 intros D R Init v i H I. induction H as [|v H IH];[exact (Init _ I)|].
 rewrite aged_mark by (exact D || (pose proof (Nat.Div0.mul_div_le u 2);lia)).
 exact (next_digit _ _ _ _ _ (mZ_pos _) R IH).
Qed.
Theorem durable_marked d r u : LvD d -> lin3e316_wide.wide d -> markedFrom d r u -> durable d r u.
Proof.
 intros D Wd M v i Hv Hi B. destruct (lin3e316_wide.wide_properties d D Wd) as (_ & L & _).
 exact (L _ (M v i Hv Hi) B).
Qed.
Theorem automatic_turns d r i u :
 viable d r -> dlam d=lamT i -> linedUp d -> markedFrom d r u ->
 forced d r u -> forall v,u<=v -> canTurn d r v.
Proof.
 intros V L A I F v J.
 destruct (drift _ _ _ _ (v-u) (proj1 V) (proj1 (proj2 (proj2 V))) L F) as [B C].
 replace (u+(v-u)) with v in B,C by lia.
 pose proof (proj1 (usable d r u V)) as M.
 destruct (Z_le_gt_dec (tollL (dP d)) (valueAt d r v (wideMarker d r v))) as [P|P].
 - left. exact P.
 - right. split;[exact B|]. split;[lia|].
   eexists. exact (proj2 (aligned_drop d _ A (I v (wideMarker d r v) J ltac:(lia)) (conj B (Z.gt_lt _ _ P)))).
Qed.
End lin3e695_turn.

Module lin3e695_edge.
Import Individual62 lin3e227_upper lin3e9_unit lin3e41_tow lin3e672_budget lin3e573_order lin3e318_three lin3e653_find lin3e659_bound lin3e663_drift
 lin3e664_head lin3e664_prefix lin3e665_align lin3e675_turn lin3e675_zero lin3e652_bound lin3e570_row.
Local Opaque AP valueAt.
Lemma forced_fit d r u :
 rapid d -> fitsRow d r u (u/2) -> forced d r u.
Proof.
 intros A [J|[_ P]];[|exact (turn_forces _ _ _ A (or_introl P))].
 unfold forced.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2))
   as (_ & [E|E] & _);fold (wideMarker d r u) in E;[lia|apply Z.leb_gt;exact E].
Qed.
Lemma neighbor_pays d r u j :
 viable d r -> rapid d -> j<u -> (AP (dP d)<valueAt d r u j)%Z ->
 (tollL (dP d)<=valueAt d r u (S j))%Z.
Proof.
 intros (V & R & _) (L & K & _) J A. rewrite adjacent by assumption.
 pose proof (aged_mark d r (u-1) j V ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia.
 destruct (two_landings _ R). nia.
Qed.
Theorem first_iff d r u :
 viable d r -> rapid d ->
 (fitsRow d r u (u/2) <-> (tollL (dP d)<=rowPrice d r u)%Z).
Proof.
 intros V R. pose proof (proj1 (usable d r u V)) as M.
 pose proof (Nat.Div0.mul_div_le u 2).
 change (fitsRow d r u (u/2) <-> (tollL (dP d)<=valueAt d r u (u/2))%Z).
 split.
 - intro F. pose proof (forced_fit d r u R F) as T.
   destruct F as [J|[_ P]].
   + refine (Z.le_trans _ _ _ (neighbor_pays d r u _ V R _ T) _);[lia|].
     apply mark_order;try lia;[exact (proj1 V)|exact (proj1 (proj2 (proj2 V)))].
   + refine (Z.le_trans _ _ _ P _). apply mark_order;try lia;[exact (proj1 V)|exact (proj1 (proj2 (proj2 V)))].
 - intro A. unfold fitsRow,pays. destruct (lt_dec (wideMarker d r u) (u/2));[auto|].
   replace (wideMarker d r u) with (u/2) by lia. auto.
Qed.
End lin3e695_edge.

Module lin3e766_turn.
Import lin3e41_tow lin3e108_end lin3e318_three lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound
 lin3e664_prefix lin3e672_lean lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3e20_zone lin3e34_tr lin3e227_upper lin3e551_read
 lin3e9_unit lin3e567_order lin3e672_budget lin3e695_edge lin3e558_quiet lin3e594_pass lin3e664_solid lin3e766_place lin3e766_lean.
Local Opaque tollL KR valueAt passGaps rowIn AP.
Definition spareRear d x G T :=
 let P:=dP d in
 if (x<=?AP P)%Z then crossedRear P x G T
 else trailRuns [sixGap P] (slotChild P x G (fall d x) T).
Lemma spare_room d r u z j G b :
 viable d r -> present d r u z -> visible z=(j,G,None,b) ->
 (4096<=G)%N /\ (KR (dP d)+tollL (dP d)+4<=Z.of_N G)%Z.
Proof.
 intros V [_ Stock] View. unfold stocked in Stock. rewrite View in Stock.
 cbn [pocket lin3e34_tr.GI] in Stock.
 assert (K:1<=dP d) by (pose proof (proj1 (proj1 (proj2 V)));lia).
 pose proof (KR_UKg _ K). pose proof (AP_UKg _ K).
 pose proof (proj1 (two_landings _ (proj1 (proj2 V)))).
 assert (U:UKg (dP d)=tollL (dP d)) by exact (UKg_C _).
 pose proof (UKg_C (dP d)) as Un. destruct b;unfold B0of in *;lia.
Qed.
Local Transparent valueAt.
Theorem spare_turn d r u G T :
 let P:=dP d in let h:=u/2 in let x:=valueAt d r u h in
 viable d r -> rapid d -> durable d r u -> linedUp d -> markedFrom d r u ->
 intact d r u h -> (4096<=G)%N -> (KR P+tollL P+4<=Z.of_N G)%Z ->
 (dM d<x<tollL P)%Z ->
 exists w Y,walks P (rowIn d r u) [(passGaps d r u h++[G],None,None)] T w Y /\
 kept d r (S u) h Y w (spareRear d x G T).
Proof.
 intros P h x V A Long Line Dig Old Min Room E.
 assert (U:h<=u) by (unfold h;pose proof (Nat.Div0.mul_div_le u 2);lia).
 destruct (lin3e664_prefix.usable d r u V) as (M & Next & Bounds).
 assert (Eq:wideMarker d r u=h).
 { destruct (lt_dec (wideMarker d r u) h) as [J|J];[|unfold h in *;lia].
   pose proof (proj1 (first_iff d r u V A) (or_introl J)) as W.
   change (tollL P<=x)%Z in W. lia. }
 rewrite Eq in Next,Bounds.
 assert (Paid:paidSteps d r u h).
 { intros i J. split.
   - exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Bounds i J))).
   - exact (Long u i (le_n _) (Nat.lt_le_incl _ _ J) (Bounds i J)). }
 unfold spareRear. fold P. destruct (x<=?AP P)%Z eqn:Test.
 - apply Z.leb_le in Test.
   assert (Steps:paidSteps d r u (S h)).
   { intros i J. destruct (Nat.eq_dec i h) as [->|N];[|exact (Paid i ltac:(lia))].
     pose proof (proj1 V) as D. destruct A as (_ & _ & Cost & _).
     assert (B:(dlo d<=x)%Z).
     { pose proof (mark_order d r 0 0 u h D (proj1 (proj2 (proj2 V))) (le_n _) U ltac:(lia) ltac:(lia)) as F.
       change (valueAt d r 0 0<=x)%Z in F.
       assert (Q:valueAt d r 0 0=r).
       { unfold valueAt,passAt. rewrite marker_zero by exact (proj1 (proj2 D)). reflexivity. }
       rewrite Q in F. pose proof (proj2 (proj2 (proj2 V))). lia. }
     split;[fold x;lia|exact (Long u h (le_n _) (le_n _) (conj B Test))]. }
   destruct (slot_walk d r u h G T V Old U Steps Min Room) as (w & W & R).
   exists w,T. exact (conj W (conj Next R)).
 - apply Z.leb_gt in Test.
   pose proof (proj2 (aligned_drop d x Line (Dig u h (le_n _) (le_n _)) (conj Test (proj2 E)))) as Drop.
   exists (afterLean d r u h),(slotChild P x G (fall d x) T). split.
   + exact (slot_lean d r u h (fall d x) T G V Min ltac:(fold P;lia) U Old Paid (conj Test (proj2 E)) Drop).
   + split;[exact Next|]. unfold afterLean. cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity.
Qed.
End lin3e766_turn.
