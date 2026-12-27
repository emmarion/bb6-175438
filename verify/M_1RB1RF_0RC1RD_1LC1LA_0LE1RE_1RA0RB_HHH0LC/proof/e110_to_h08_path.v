(* 38 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e103_to_xv8_ftr
 e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e264_to_e297_weight
 e267_to_e581_range e26_to_e485_digits e272_to_e501_sheet e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e292_account_to_send e30_to_e40_chk
 e313_to_e593_input e343_to_e695_law e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e424_to_e581_prices e491_to_e706_join e495_class_to_class
 e499_to_e512_hit e503_to_e538_tests e516_to_e715_compare e522_to_e566_weight e537_to_e575_mod e547_to_h17_limit e565_to_exv_law e577_to_h36_gate
 e580_to_e581_gate e610_to_h07_all e74_to_e196_spill e84_to_zq_form.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e110_c0.
Import Znumtheory Zpow_facts.
Local Open Scope Z_scope.
Lemma odd_cancel (q x : Z) (k : nat) : Z.odd q = true -> (q * x) mod 4 ^ Z.of_nat k = 0 -> x mod 4 ^ Z.of_nat k = 0.
Proof.
  intros Hq H.
  assert (H4 : 0 < 4 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
  apply Z.mod_divide in H; [|lia]. apply Z.mod_divide; [lia|].
  apply (Znumtheory.Gauss _ q); [exact H|].
  replace 4 with (2 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia.
  apply Znumtheory.rel_prime_sym. apply Zpow_facts.rel_prime_Zpower_r; [lia|].
  apply Znumtheory.rel_prime_sym. apply Znumtheory.prime_rel_prime; [exact Znumtheory.prime_2|].
  intros [t Et]. rewrite Et in Hq. rewrite Z.odd_mul in Hq. cbn in Hq. rewrite andb_false_r in Hq. discriminate.
Qed.
End lin3e110_c0.

Module lin3e253_space.
Import lin3k_phi lin3b1_jump lin3e20_zone lin3e27_inv lin3e34_tr lin3e251_deposit lin3e251_action lin3e40_w4 lin3e38_lvl lin3e39_inst lin3e42_fast
 lin3e42_e3 lin3e38_sz lin3e213_train lin3e214_end lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Definition pre4 ka := InvL (front4 ka) (ka+9) (c4h ka) (lamT 2) (kapT ka 2) (lo4K ka) (M4K ka).
Definition zone4 ka st := [lvOf (front4 ka) st].
Definition six4 ka := (6*lin3e0_fastphi.LpF (front4 ka))%N.
Definition waiting4 ka h : lst := ([],six4 ka,Some (N.of_nat h),None).
Lemma stored_eq ka h Rt : stored4 ka h Rt=runsZ (front4 ka) (zone4 ka (waiting4 ka h)) Rt.
Proof.
 unfold stored4. cbv zeta.
 replace (N.of_nat (6*Lp (front4 ka)+2)-2)%N with (six4 ka)
    by (unfold six4;rewrite lin3e0_fastphi.LpF_eq,LpN_eq;lia).
 reflexivity.
Qed.
Lemma train4_room ka e h :
 3<=ka -> front4 ka+front4 ka+6<=e -> (p4 e<=3*Z.of_nat h)%Z ->
 pre4 ka (waiting4 ka h).
Proof.
 intros K D H. set (P:=front4 ka) in *.
 assert (Q:S (S (S (S (S (S (P+P))))))<=e) by lia.
 pose proof (compare_p4 _ _ Q) as J. rewrite !fourS,p4plus in J.
 assert (R:RegA P) by exact (regA_PL ka 3 K).
 pose proof (A_big _ (proj1 R)) as A. rewrite <-p4_eq in A.
 assert (B:(4*M4K ka<=4^Z.of_nat P)%Z).
 { unfold M4K. change (PL ka 3) with P. lia. }
 split;[apply TrGL_nil|]. split;[reflexivity|]. split;[nia|].
 assert (U:(1024*(4^Z.of_nat P*4^Z.of_nat P)<=Z.of_N (N.of_nat h))%Z).
 { rewrite <-p4_eq. clear - A H J. nia. }
 exact (pos_room P (M4K ka) (N.of_nat h) R B U).
Qed.
End lin3e253_space.

Module lin3e253_transfer.
Import lin3e9_unit lin3e236_fresh lin3e238_cross lin3e237_cycle lin3e243_affine lin3e243_range lin3e244_cap lin3e245_last lin3e245_fire lin3e38_up
 lin3e251_loaded lin3e236_deposit lin3e223_place lin3e230_cost lin3e251_loop lin3e252_cycle lin3e252_link lin3e252_amount lin3e39_inst.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition syncedAt ka rs y v :=
 synced4 ka (last rs 0%Z) (Z.of_nat (y-2)) /\
 balance4 ka (last rs 0%Z) (Z.of_nat (y-2))=v.
Definition update4 ka v := (lamT 2*v+kapT ka 2)%Z.
Lemma transfer4 ka r h u rs y g gf rho m s inc :
 let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in let a:=deposit s m inc in
 let v:=balance4 ka (last rs 0%Z) (Z.of_nat (y-2)) in
 3<=ka -> rs<>[] -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 z=(rsOf z,topSix ka,Some g,Some gf) ->
 measured4 ka (frontLast ka d z) g rho m s inc ->
 (Z.of_nat y<=2*thirdGap (front3 ka) gf)%Z ->
 (Z.of_N (Z.to_N (thirdGap (front3 ka) gf))-Z.of_N (bOf (fourthSize ka) s)=v)%Z /\
 syncedAt ka xs (N.to_nat a) (budget4 ka (last rs 0%Z)) /\
 (synced4 ka (last rs 0%Z) (Z.of_nat (y-2)) ->
  syncedAt ka xs (N.to_nat a) (update4 ka v)).
Proof.
 intros z d xs a v K R F Len Al St M Y.
 assert (G:trainGap z=g) by (rewrite St;reflexivity).
 assert (B:backGap z=gf) by (rewrite St;reflexivity).
 destruct (measure_cycle4 ka r h u rs y g gf rho m s inc K R F Len Al G B Y M)
   as (_ & E & U & H & T).
 fold a in U,H,T. fold v in E.
 assert (L:(2<=a)%N) by (unfold a,deposit,bigToken;lia).
 assert (P:Z.of_nat (N.to_nat a-2)=(Z.of_N a-2)%Z) by lia.
 assert (Q:last xs 0%Z=next4 ka (last rs 0%Z))
    by exact (proj1 (cycle4_values ka r h u rs y K R F Len Al)).
 split;[exact E|]. unfold syncedAt. rewrite Q.
 rewrite E in T. split.
 - split;[rewrite P;exact H|exact (previous4 _ _ _ L U)].
 - intro I. rewrite P. exact (conj H (T I)).
Qed.
End lin3e253_transfer.

Module lin3e253_offer.
Import lin3e20_zone lin3e30_carry lin3e236_fresh lin3e243_affine lin3e243_range lin3e244_cap lin3e251_loaded lin3e251_deposit lin3e251_action
 lin3e251_resume lin3e251_loop lin3e253_space lin3e253_transfer.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tail4 ka st Rt := runsZ (front4 ka) (zone4 ka st) Rt.
Definition acts4 ka v st st' :=
 forall X, AscV (front4 ka) (Z.of_N X) v (zone4 ka st) X (zone4 ka st').
Lemma offer_advance ka r h u rs y v st st' Rt :
 let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in
 3<=ka -> rs<>[] -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 syncedAt ka rs y v -> acts4 ka v st st' ->
 offers4 ka d z y (tail4 ka st Rt)
   (fun a R => R=tail4 ka st' Rt /\ syncedAt ka xs (N.to_nat a) (update4 ka v)).
Proof.
 intros z d xs K R F Len Al (H & <-) A g gf rho m s inc St M Y.
 destruct (transfer4 ka r h u rs y g gf rho m s inc K R F Len Al St M Y)
    as (E & _ & Next).
 exists (tail4 ka st' Rt). split;[exact (conj eq_refl (Next H))|].
 exact (upper_action _ _ _ _ _ _ _ _ (proj1 (proj1 M)) E (A _) ).
Qed.
End lin3e253_offer.

Module lin3e272_residue.
Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e267_law lin3e229_hit lin3e270_range.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma hit_mod_target P m b c d r T :
 RegSz P -> 0<m -> (exists u,4^Z.of_nat (S P)=u*m) ->
 (exists w, AP P-(r-3)=T+w*m) ->
 b mod m=r -> c mod m=r ->
 hitY P b c d mod m=(5*T+19) mod m.
Proof.
 intros R H [u E] [w W] B C.
 rewrite (lin3e38_sz.AP_R P R) in W. pose proof (pow4_L P) as D.
 rewrite E in D. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (Z.div_mod b m ltac:(lia)) as J.
 pose proof (Z.div_mod c m ltac:(lia)) as L. rewrite B in J. rewrite C in L.
 unfold hitY.
 replace (4^Z.of_nat P*(32+128*(d-b))) with ((8+32*(d-b))*(u*m)) by (rewrite <-E;ring).
 replace ((8+32*(d-b))*(u*m)-15*Z.of_nat P-26-b-4*c) with
   (5*T+19+((8+32*(d-b))*u-10*u+5*w-b/m-4*(c/m))*m).
 - rewrite Z_mod_plus_full. reflexivity.
 - rewrite !Z.mul_sub_distr_r,!Z.mul_add_distr_r.
   rewrite (Z.mul_comm m (b/m)) in J. rewrite (Z.mul_comm m (c/m)) in L.
   rewrite <-!Z.mul_assoc. lia.
Qed.
Local Opaque PL AP mZ target residue hitValue hitCost KR.
Theorem collision_residue ka i h b c d :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 b mod mZ h=residue ka h i -> c mod mZ h=residue ka h i ->
 hitValue (sizeAt ka i) d (hitCost (sizeAt ka i) b c) mod mZ h=
 (5*target ka i+19) mod mZ h.
Proof.
 intros K J H B C.
 rewrite hit_closed by exact (regPL ka _ K).
 exact (hit_mod_target _ _ b c d _ _ (regPL ka _ K) (mZ_pos h)
   (window_multiple ka h i K H) (small_residue ka h i K J H) B C).
Qed.
End lin3e272_residue.

Module lin3e391_narrow.
Import lin3e20_zone lin3e38_sz lin3e41_tow lin3e42_fast lin3e257_budget lin3e257_gate lin3e257_peak lin3e257_forget lin3e257_jump lin3e289_part
 lin3e391_range lin3e288_class lin3e229_hit lin3e271_full lin3e277_rows lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque hitCost hitValue train_cost.
Lemma narrow_value d b c x :
 let P:=dP d in
 LvD d -> RegA P -> 0<=b<=x -> 0<=c -> c<=dM d -> x<=dM d ->
 0<=hitValue P x (Z.of_N (train_cost P b c)) /\
 4*hitValue P x (Z.of_N (train_cost P b c))<=p4 (2*S P+2).
Proof.
 intros P D [R _] B C U V.
 pose proof (max_width d D) as W. fold P in W.
 pose proof (train_price _ b c D (proj1 B) C) as T. fold P in T.
 rewrite T,hit_closed by exact R.
 split;[exact (proj1 (hit_band _ _ _ _ R B C ltac:(lia) ltac:(lia)))|].
 rewrite p4_eq. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 pose proof (A_big _ R).
 assert (E:4*x<=4^Z.of_nat P) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) E). nia.
Qed.
End lin3e391_narrow.

Module lin3e422_light.
Import lin3e20_zone lin3e38_up lin3e41_tow lin3e42_fast lin3e213_train lin3e257_budget lin3e257_gate lin3e257_peak lin3e257_counts lin3e257_free
 lin3e258_scale lin3e258_forecast lin3e259_shape lin3e259_linked lin3e283_age lin3e283_scheme lin3e287_test lin3e283_test lin3e263_rule lin3e288_table
 lin3e294_gate lin3e263_tick lin3e273_local lin3e290_funds lin3e297_weight lin3e292_price lin3e391_narrow lin3e391_range lin3e230_cost lin3e288_class
 lin3e93_sweep.
Local Open Scope nat_scope.
Definition light d r (v:fields) :=
 let '(j,_,a,b):=v in
 match a,b with
 | Some g,Some f =>
   (Z.of_nat (weight (dP d) (outR d r j) g (Z.to_N (thirdGap (dP d) f)))<=8*p4 (S (Pnx (dP d))))%Z
 | _,_=>False
 end.
Fixpoint light_rows ds ss r {struct ds} : Prop :=
 match ds,ss with
 | d::tail,s::t =>
   match tail with
   | []=>light d r (brief s)
   | _::_=>light_rows tail t (forecast d r (brief s))
   end
 | _,_=>False
 end.
Local Opaque forecast outR payable light lin3e259_origin.incoming.
End lin3e422_light.

Module lin3e567_age.
Import lin3e257_exit lin3e530_ledger lin3e27_geo lin3e39_inst lin3e550_first lin3e41_fin lin3e39_link lin3e549_four lin3e565_tail lin3e40_w4
 lin3e566_law lin3e567_identify lin3e567_tests lin3e567_class lin3e537_test lin3e537_cross.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap
 lin3e257_div.token lin3e257_div.bill lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lamT
 kapT.
Local Transparent exitR.
Lemma read_marker l c r u j :
 2<=l -> (j<=u)%nat ->
 passAt l c r u j=Nat.iter j (reG l c) (inputAt l c r (u-j)).
Proof.
 intros L. revert u. induction j as [|j IH];intros u J.
 - rewrite Nat.sub_0_r. change (passAt l c r u 0=inputAt l c r u). unfold passAt,exitR.
   change (Z.of_nat 0%nat) with 0. rewrite !Z.pow_0_r,Z.mul_1_l,Z.div_1_r.
   apply exact_quotient;[lia|]. unfold vL. ring.
 - destruct u as [|u];[lia|].
   rewrite (next_marker l c r L u j ltac:(lia)),IH by lia. reflexivity.
Qed.
Definition thirdMarker k h j := exitR (lamT 2) (kapT k 2) (thirdValue k h) j.
End lin3e567_age.

Module lin3e567_order.
Import lin3e257_exit lin3e530_ledger lin3e27_geo lin3e39_inst lin3e550_first lin3e565_tail lin3e566_law lin3e567_age lin3e524_update lin3e523_paid
 lin3e555_order.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap
 lin3e257_div.token lin3e257_div.bill lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save lin3e252_amount.budget4 lamT
 kapT.
Local Transparent exitR.
Lemma marker_zero l c r : 2<=l -> exitR l c r 0=r.
Proof.
 intro L. unfold exitR. change (Z.of_nat 0%nat) with 0. rewrite !Z.pow_0_r,Z.mul_1_l,Z.div_1_r.
 apply exact_quotient;[lia|]. unfold vL. ring.
Qed.
End lin3e567_order.

Module lin3e573_order.
Import lin3e41_tow lin3e530_ledger lin3e570_row lin3e27_geo lin3e523_paid lin3e524_update lin3e555_order lin3e567_order.
Local Open Scope nat_scope.
Definition valueAt d r := passAt (dlam d) (dkap d) r.
Definition capital d r := vL (dlam d) (dkap d) r.
Lemma mass_mark d r h j :
 LvD d -> j<=h ->
 (capital d (valueAt d r h j)=gainAt (dlam d) h j*capital d r)%Z.
Proof.
 intros D J. unfold capital,valueAt,passAt,inputAt,gainAt.
 rewrite exit_mass,scaled_mass by (exact (proj1 (proj2 D)) || lia). ring.
Qed.
Theorem mark_order d r u j v m :
 LvD d -> (0<=capital d r)%Z -> j<=u -> m<=v -> u<=v -> j<=m ->
 (valueAt d r u j<=valueAt d r v m)%Z.
Proof.
 intros D B J M H A. pose proof (proj1 (proj2 D)) as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B (gain_order (dlam d) u j v m L J M H A)) as E.
 rewrite <-(mass_mark d r u j D J),<-(mass_mark d r v m D M) in E.
 unfold capital,vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (dlam d-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Lemma row_order d r u v :
 LvD d -> (0<=capital d r)%Z -> u<=v -> (rowPrice d r u<=rowPrice d r v)%Z.
Proof.
 intros D B H. apply mark_order;try assumption;
   [pose proof (Nat.Div0.mul_div_le u 2)|pose proof (Nat.Div0.mul_div_le v 2)|apply Nat.div_le_mono];lia.
Qed.
Definition maxAge m := 8+4*m.
Definition priceRange d r m :=
 (dlo d<=r /\ rowPrice d r (maxAge m)<=dM d)%Z.
Lemma valid_mark d r m u j :
 LvD d -> (0<=capital d r)%Z -> priceRange d r m -> u<=maxAge m -> j<=u/2 ->
 (dlo d<=valueAt d r u j<=dM d)%Z.
Proof.
 intros D B [L U] H J. pose proof (Nat.Div0.mul_div_le u 2).
 split.
 - pose proof (mark_order d r 0 0 u j D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
   unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
   exact (Z.le_trans _ _ _ L V).
 - pose proof (Nat.Div0.mul_div_le (maxAge m) 2).
   refine (Z.le_trans _ _ _ (mark_order d r u j (maxAge m) (maxAge m/2) D B ltac:(lia) ltac:(lia) H _) U).
   transitivity (u/2);[exact J|apply Nat.div_le_mono;lia].
Qed.
End lin3e573_order.

Module lin3e573_land.
Import lin3e229_hit lin3e41_tow lin3e42_fast lin3e570_row lin3e570_slots lin3e570_block lin3e391_narrow lin3e573_order lin3e93_sweep.
Local Open Scope nat_scope.
Definition hitAt d r u :=
 hitValue (dP d) (rowPrice d r (u+3)) (Z.of_N (feeAt d r u)).
Lemma row_hit d r u :
 RegA (dP d) -> (0<=capital d r)%Z ->
 (forall h,S u<=h<=u+3 -> rowFund d r h) ->
 (0<=hitAt d r u /\ 4*hitAt d r u<=p4 (2*S (dP d)+2))%Z.
Proof.
 intros R B F. pose proof (proj1 (proj1 (F (S u) ltac:(lia)))) as D.
 destruct (price_bounds _ _ _ (F (S u) ltac:(lia))) as [Y _].
 destruct (price_bounds _ _ _ (F (S (S u)) ltac:(lia))) as [A C].
 pose proof (proj2 (price_bounds _ _ _ (F (u+3) ltac:(lia)))) as X.
 exact (narrow_value d (rowPrice d r (S u)) (rowPrice d r (S (S u))) (rowPrice d r (u+3))
    D R (conj Y (row_order d r (S u) (u+3) D B ltac:(lia))) A C X).
Qed.
End lin3e573_land.

Module lin3e574_hit.
Import lin3e41_fin lin3e566_law lin3e573_land.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e39_inst.lam3
 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT lin3e271_full.train_cost lin3e288_reserve.save
 lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition highD k := d4K k 0 0 0.
Definition highHit k h := hitAt (highD k) (thirdValue k 0) h.
End lin3e574_hit.

Module lin3e576_gain.
Import lin3e530_ledger lin3e27_geo lin3e550_first lin3e567_age lin3e523_paid lin3e555_order lin3e567_order lin3e565_tail lin3e566_law lin3e39_inst.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e562_history.lastAt
 lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill lin3e252_amount.budget4 lamT kapT lam3
 kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma unused_gain l h j :
 3<=l -> (j<=h)%nat -> gainAt l h j<=l^Z.of_nat (h+j).
Proof.
 intros L J. unfold gainAt.
 replace (Z.of_nat (h+j)) with (2*Z.of_nat j+Z.of_nat (h-j)) by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 apply Z.pow_le_mono_l. unfold muL. rewrite Z.pow_2_r. nia.
Qed.
End lin3e576_gain.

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

Module lin3e579_sync.
Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e110_c0 lin3e555_order lin3e573_order lin3e579_speed lin3e267_class lin3e35_kap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cancel_value d c j v :
 Z.Even (dlam d) -> capital d c mod mZ j=0 -> capital d v mod mZ j=0 ->
 v mod mZ j=c mod mZ j.
Proof.
 intros [b B] H A. pose proof (mZ_pos j) as U.
 assert (W:((dlam d-1)*(v-c)) mod mZ j=0).
 { replace ((dlam d-1)*(v-c)) with (capital d v-capital d c) by (unfold capital,vL;ring).
   rewrite Zminus_mod,A,H,Z.sub_diag,Zmod_0_l. reflexivity. }
 assert (J:Z.odd (dlam d-1)=true) by (apply Z.odd_spec;exists (b-1);lia).
 pose proof (odd_cancel _ _ (S j) J W) as V. change ((v-c) mod mZ j=0) in V.
 replace v with (v-c+c) by ring. rewrite Z.add_mod,V,Z.add_0_l,Z.mod_mod by lia. reflexivity.
Qed.
Lemma at_width k i cl h a b w r u l j :
 let d:=descriptor k i cl h a b w in
 (3<=k)%nat -> (2*S j<=PbK k)%nat -> LvD d -> (l<=u)%nat ->
 (S j<=speed (S i)*(u-l))%nat ->
 valueAt d r u l mod mZ j=cT k (S i) mod mZ j.
Proof.
 intros d K H D U A.
 apply (cancel_value d _ _ _ (scale_even (S i))).
 - unfold capital,vL. rewrite Z.add_comm. exact (res_tower k j (S i) K H).
 - rewrite mass_mark by assumption. unfold gainAt. rewrite <-Z.mul_assoc.
   pose proof (scale_age (S i) (u-l) j (capital d r) A) as B.
   change ((dlam d^Z.of_nat (u-l)*capital d r) mod mZ j=0) in B.
   rewrite Z.mul_mod,B,Z.mul_0_r,Zmod_0_l by (pose proof (mZ_pos j);lia). reflexivity.
Qed.
End lin3e579_sync.

Module lin3e581_paid.
Import lin3e9_inv lin3e41_tow lin3e570_row lin3e573_land lin3e570_slots lin3e570_block lin3e579_speed lin3e267_class lin3e35_kap lin3e271_full
 lin3e579_sync lin3e38_lvl lin3e272_residue lin3e267_law lin3e580_sound lin3e581_range lin3e581_gate.
Local Open Scope Z_scope. Local Open Scope N_scope. Local Open Scope nat_scope.
Definition accepts P (x:Z) :=
 exists a j t, allGate (2*S P+2) a j t (Z.to_N x mod 4^N.of_nat (S j))=true.
Theorem paid_hit k i cl h a b w r u :
 let d:=descriptor k i cl h a b w in let j:=childH k i in
 6<=k -> 2<=i -> 2*S j<=PbK k -> j<=PL k 2 -> LvD d ->
 rowFund d r (S u) -> rowFund d r (S (S u)) ->
 (0<=hitAt d r u)%Z ->
 S j<=speed (S i)*(S u-S u/2) ->
 allGate (2*S (dP d)+2) j j 0 (Z.to_N (hitAt d r u) mod 4^N.of_nat (S j))=true.
Proof.
 intros d j K I0 H J D F G X A.
 assert (L:forall v,S u<=v -> (rowPrice d r v mod mZ j=residue k j i)%Z).
 { intros v V. unfold residue. apply (at_width k i cl h a b w r v (v/2) j ltac:(lia) H D).
   - pose proof (Nat.Div0.mul_div_le v 2);lia.
   - eapply Nat.le_trans;[exact A|]. apply Nat.mul_le_mono_l.
     pose proof (Nat.div_mod (S u) 2 ltac:(lia)).
     pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
     pose proof (Nat.Div0.mul_div_le v 2). lia. }
 assert (E:(hitAt d r u mod mZ j=bill k i mod mZ j)%Z).
 { unfold hitAt,feeAt.
   rewrite (train_price d _ _ D (proj1 (price_bounds _ _ _ F)) (proj1 (price_bounds _ _ _ G))).
   exact (collision_residue k i j _ _ _ ltac:(lia) H J (L _ (le_n _)) (L (S (S u)) ltac:(lia))). }
 assert (Y:(Z.to_N (bill k i mod mZ j)=(Z.to_N (hitAt d r u) mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact X;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite <-Y. exact (bill_gate k i K I0).
Qed.
End lin3e581_paid.

Module lin3e582_route.
Import lin3e41_tow lin3e229_hit lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e19_cert lin3e273_merge lin3e580_sound lin3e581_paid
 lin3e273_local lin3e93_sweep.
Local Open Scope Z_scope.
Definition childReady (n:nat) (Y:Z) :=
 forall P rho g, n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Definition route P x g :=
 let n:=(2*S P+2)%nat in let y:=hitValue P x (Z.of_N g) in
 0<=y /\ 2*y<=5*4^Z.of_nat n /\ childReady n y.
Lemma accepted_route P x g :
 let y:=hitValue P x (Z.of_N g) in
 (0<=y /\ 4*y<=p4 (2*S P+2)) -> accepts P y -> route P x g.
Proof.
 intros y [L U] (a & j & t & W). rewrite p4_eq in U.
 assert (H:2*y<=5*4^Z.of_nat (2*S P+2)) by lia.
 split;[exact L|]. split;[exact H|]. intros q rho b E A B C D.
 exact (all_sound q _ rho b y a j t E A B C D L H W).
Qed.
Lemma old_route d x g : lin3e273_local.landing d x g -> route (dP d) x g.
Proof.
 intros (L & H & W). split;[exact L|]. split;[exact H|].
 intros q rho b E A B C D.
 exact (gate_sound q _ rho b _ (dkc d) (djc d) (dkk d) E A B C D L H W).
Qed.
End lin3e582_route.

Module lin3e582_child.
Import lin3e41_tow lin3e230_enter lin3e237_value lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost lin3r_rules lin3r_round
 lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e17_valb lin3e20_asc lin3e20_zone lin3e27_law lin3e34_tr lin3e276_enter lin3e526_scan
 lin3e526_child lin3e525_tick lin3e257_gate lin3e582_route.
Local Open Scope Z_scope.
Definition readyRow d r rs G g gf := scanned d r rs /\
 readyGap d (rs,G,Some g,Some gf) /\
 route (dP d) (outR d r (length rs)) g /\ 0<=thirdGap (dP d) gf.
Theorem route_child d r rs G g gf s n Y :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 readyRow d r rs G g gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P rs r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros row P x (Scan & (HG & Hg) & (L & V & W) & U) S0 R.
 pose proof Scan as ((D & _) & _ & E).
 change (G=(6*lin3e0_fastphi.LpF P)%N) in HG. subst G.
 destruct (scan_labels d r rs s n Y Scan S0 R)
   as (Bs & a & b & h & rho & m & X & M & Z0 & O & Q).
 assert (HP:(2<=P)%nat) by exact (proj1 D).
 change (last (newL P r rs) 0=x) in E. fold P in M,O,Q. rewrite E in O,Q.
 destruct (mergeB_ok _ _ _ _ _ _ _ _ 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia).
 destruct (W (pc3 P) rho (g-4)%N J ltac:(unfold pc3;lia) I ltac:(clear - Hg;lia)
    ltac:(fold P;rewrite Q,N2Z.inj_sub by lia;reflexivity))
    as (ct & u & inc & HC & T).
 assert (Z1:(2*pc3 P+3)%nat=S (Pnx P)) by (unfold pc3,Pnx;lia).
 rewrite Z1 in HC,T. rewrite J in M.
 assert (HU:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 exists Bs,u,(inc+m)%N.
 refine (conj Z0 (conj (proj1 X) (conj (conj T (child_account P x g rho m ct u inc Hg O Q HC T)) _))).
 exact (enter_child P s n Y _ g gf Bs a b h rho m ct u inc
    ltac:(clear - HP;lia) X M Hg HC U HU).
Qed.
Lemma old_ready d r rs G g gf : charged d r rs G g gf -> readyRow d r rs G g gf.
Proof. intros (S0 & A & L & U). exact (conj S0 (conj A (conj (old_route _ _ _ L) U))). Qed.
End lin3e582_child.

Module lin3e582_rows.
Import lin3e41_tow lin3e257_budget lin3e232_odd lin3r_round lin3b2_rle lin3e9_inv lin3e20_zone lin3e34_tr lin3e257_gate lin3e258_forecast
 lin3e277_balance lin3e277_rows lin3e276_stop lin3e582_child lin3e299_loose lin3e537_drive.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem route_stop d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 (5<=P)%nat -> readyRow d r rs G g gf -> short_input P x g gf ->
 stops_above P r row x g gf.
Proof.
 intros row P x J B A s n Y S0 R.
 destruct (route_child d r rs G g gf s n Y B S0 R)
   as (Bs & u & m & E & T & U & Run).
 destruct B as (_ & _ & (C & _) & V).
 destruct (measured_short P x g gf u m J A C V U) as (M & L).
 destruct (stop_odd (Pnx P) u m _ (proj1 U) L) as (O & Next).
 exists Bs,u,m. refine (conj E (conj T (conj U _))).
 intros l Rt. eexists. split.
 - exact (progress_evstep_trans _ _ _ _ (Run l Rt)
     (Next (ls l (btoks Bs)) (den Rt 0inf))).
 - exact (conj O (conj M eq_refl)).
Qed.
Lemma route_last d r rs G g gf :
 let row:lst:=(rs,G,Some g,Some gf) in
 readyRow d r rs G g gf ->
 last_test d r (brief row) -> run_rows d [] row [] r.
Proof.
 intros row B [J A]. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 destruct (route_stop d r rs G g gf J B A s n Y S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (Run l Rt) as (dst & U & V).
 exists dst. split;[exact U|].
 exists Bs,u,m. exact (conj E (conj T (conj M (conj eq_refl V)))).
Qed.
Lemma route_lift d e ds r rs G g gf z t :
 let row:lst:=(rs,G,Some g,Some gf) in let v:=brief row in
 dP e=Pnx (dP d) -> readyRow d r rs G g gf -> run_rows e ds z t (forecast d r v) ->
 run_rows d (e::ds) row (z::t) r.
Proof.
 intros row v Size B N. unfold run_rows. cbv zeta. intros s n Y S0 R l Rt.
 set (P:=dP d) in *.
 destruct (route_child d r rs G g gf s n Y B S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 B))) M)
   as [A J].
 fold P in Size. fold P in A,J. rewrite <-Size in A,J.
 set (zs:=zoneT (e::ds) (z::t) []).
 specialize (Run l (runsZ (Pnx P) zs Rt)).
 destruct (N u m _ A J (ls l (btoks Bs)) Rt) as (dst & U & V).
 fold zs in U. rewrite Size in U.
 exists dst. split;[exact (progress_trans _ _ _ _ Run U)|].
 exists Bs,u,m. exact (conj E (conj T (conj M V))).
Qed.
Theorem route_drive d ds ss r rs G g gf C x v :
 let P:=dP d in let row:lst:=(rs,G,Some g,Some gf) in
 readyRow d r rs G g gf ->
 drives (Pnx P) ds ss (forecast d r (brief row)) C x v ->
 drives P (d::ds) (row::ss) r C x v.
Proof.
 intros P row B N s n Y S0 R l Rt.
 destruct (route_child d r rs G g gf s n Y B S0 R)
   as (Bs & u & m & E & T & M & Run).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 B))) M)
   as [A J].
 specialize (Run l (runsZ (Pnx P) (zoneT ds ss [loose C v]) Rt)).
 destruct (N u m _ A J (ls l (btoks Bs)) Rt) as (dst & U & V).
 exists dst. split;[exact (progress_trans _ _ _ _ Run U)|].
 exists Bs,u,m. exact (conj E (conj T (conj M V))).
Qed.
End lin3e582_rows.

Module lin3e582_path.
Import lin3e20_zone lin3e41_tow lin3e34_tr lin3e257_budget lin3e258_forecast lin3e277_rows lin3e526_stop lin3e582_child lin3e582_rows.
Local Open Scope nat_scope.
Fixpoint shortPath d (ds:list ldat) (row:lst) (t:list lst) (r:Z) {struct ds} : Prop :=
 match row with
 | (rs,G,Some g,Some gf) =>
    readyRow d r rs G g gf /\
    match ds,t with
    | [],[] => last_test d r (brief row)
    | e::es,z::zs => dP e=Pnx (dP d) /\ shortPath e es z zs (forecast d r (brief row))
    | _,_ => False
    end
 | _ => False
 end.
Theorem shortPath_sound d ds row t r : shortPath d ds row t r -> run_rows d ds row t r.
Proof.
 revert d row t r. induction ds as [|e es IH];
 intros d [[[rs G] [g|]] [gf|]] t r;try contradiction.
 - intros [B L]. destruct t;[exact (route_last _ _ _ _ _ _ B L)|contradiction].
 - intros [B L]. destruct t as [|z zs];[contradiction|].
   destruct L as [E U]. exact (route_lift _ _ _ _ _ _ _ _ _ _ E B (IH _ _ _ _ U)).
Qed.
Lemma previous_short d ds row t r : stops d ds row t r -> shortPath d ds row t r.
Proof.
 revert d row t r. induction ds as [|e es IH];
 intros d [[[rs G] [g|]] [gf|]] t r;try contradiction.
 - intros [B L]. destruct t;[exact (conj (old_ready _ _ _ _ _ _ B) L)|contradiction].
 - intros [B L]. destruct t as [|z zs];[contradiction|].
   destruct L as [E U]. exact (conj (old_ready _ _ _ _ _ _ B) (conj E (IH _ _ _ _ U))).
Qed.
End lin3e582_path.

Module lin3e582_raw.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e11_inv lin3e16_child lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law lin3e30_carry
 lin3e34_tr lin3e503_direct lin3e15_ucls lin3e40_lvg lin3e525_pass lin3e525_raw lin3e582_route.
Local Open Scope Z_scope.
Section BeforeAlignment.
Variable cl:ucl.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvG cl P h c lam kap lo M ent k0 D0.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := 128 * 4 ^ Z.of_nat P.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Let K := KR P.
Let OG := OGc q K true.
Let PEv := PEc q K true.
Hypothesis P4 : (4<=P)%nat.
Let B0 := B0of P M.
Theorem paid_carry X r rs g gf z Y1 z' : GI P M (rs, L6, Some g, Some gf) -> tested cl P lo M r rs ->
  debB Pc = true ->
  let l := newL P r rs in
  let rl := last l 0 in
  merge_test P D0 rl ->
  let psiEd := A * rl + PEv in
  let Yz := psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8) in
  0 <= Yz -> 2 * Yz <= 5 * 4 ^ Z.of_nat PE ->
  childReady PE Yz ->
  let y := Z.of_N gf - Z.of_nat (debc Pc) - U16' P in
  0 <= y -> 0 <= U16' P ->
  let Psi15 := CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)) in
  forall X2 b2 : Z,
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55) ->
  15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')) ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> B0 <= Z.of_N (Y1 - 2) ->
  AscV P X r (lvOf P (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf P (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  GI P M (removelast l, (Y1 - 2)%N, None, None).
Proof.
  intros HG HC _ l rl HM psiEd Yz _ _ HW. apply (var_carry_by cl P h c lam kap lo M ent k0 D0 HKc P4 X r rs g gf z Y1 z' HG HC HM).
  intros rho g0 Hr Hg E. exact (HW Pc rho g0 ltac:(unfold PE, Pc, q; clear; lia) ltac:(unfold Pc; clear; lia) Hr Hg E).
Qed.
End BeforeAlignment.
End lin3e582_raw.

Module lin3e582_tick.
Import lin3e19_cert lin3e20_zone lin3e27_law lin3e34_tr lin3e503_direct lin3e41_tow lin3e257_div lin3e230_cost lin3e30_e2c lin3e35_cst lin3e36_deb
 lin3e525_tick lin3e582_raw lin3e582_route lin3e577_tick.
Local Open Scope Z_scope.
Definition reserved d u g gf :=
 let P:=dP d in
 route P u g /\ 0<=thirdGap P gf /\
 2<=token P u g /\ B0of P (dM d)<=token P u g-2.
Theorem reserved_up d r rs g gf z z' :
   budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,Some gf) ->
   merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) ->
   reserved d (lastPaid (dP d) r rs) g gf ->
   goesUp (Pnx (dP d)) (further (dP d) (lastPaid (dP d) r rs) g gf) z z' ->
   goesUp (dP d) r (lvOf (dP d) (rs,sixGap (dP d),Some g,Some gf)::z)
     (lvOf (dP d) (afterCarry (dP d) r rs g)::z').
Proof.
 intros [D [K L]] B F J IH X.
 set (P:=dP d) in *. set (u:=lastPaid P r rs) in *.
   destruct J as ((Y & W & C) & A & E & R).
   assert (T0:debB (2*P+3)=true) by (apply debB_all;lia).
   assert (H0:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
   destruct (exact_fees P u g) as (X1 & X2).
   assert (J:B0of P (dM d)<=Z.of_N (Z.to_N (token P u g)-2)).
   { change (B0of P (dM d)<=token P u g-2) in R. clear - R. lia. }
   exact (proj1 (paid_carry (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D K X r rs g gf z
      (Z.to_N (token P u g)) z' B L T0
      F Y W C A H0 _ _ X1 X2 (IH (token P u g)) J)).
Qed.
End lin3e582_tick.

Module lin3e594_prefix.
Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e34_tr lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order.
Local Open Scope nat_scope.
Definition saved d r u j := ledger (dlam d) (dkap d) r u j.
Definition passGaps d r u j := gapsOf (dP d) (saved d r u j).
Definition records d r u j :=
 Forall (fun v=>(dlo d<=v<=dM d)%Z) (saved d r u j).
Lemma paid_gaps d r u j :
 LvD d -> records d r u j ->
 map gz (passGaps d r u j)=map (gOut (KR (dP d))) (saved d r u j) /\
 Forall (fun g=>(4096<=g)%N) (passGaps d r u j).
Proof.
 intros (_ & _ & _ & _ & _ & D & _) W. unfold passGaps,gapsOf.
 unfold records in W. rewrite Forall_forall in W. rewrite map_map,Forall_map,Forall_forall.
 split;[apply map_ext_in|];intros x X;specialize (D _ (W x X));unfold gz,gOut.
 - rewrite Z2N.id by lia. lia.
 - lia.
Qed.
Lemma scan_record d r u j :
 LvD d -> records d r u j -> j<=u ->
 let P:=dP d in let a:=rowIn d r u in let gs:=map gz (passGaps d r u j) in
 rAt (KR P) a gs=valueAt d r u j /\
 removelast (trR (KR P) a gs)=map (valueAt d r u) (seq 0 j).
Proof.
 intros D R H P a gs. unfold gs. rewrite (proj1 (paid_gaps _ _ _ _ D R)).
 change (rAt (KR P) a (map (gOut (KR P)) (saved d r u j))=valueAt d r u j /\
  removelast (newL P a (saved d r u j))=map (valueAt d r u) (seq 0 j)).
 rewrite <-(trR_last (KR P) _ _). unfold a,saved,rowIn.
 split.
 - exact (last_ledger _ _ _ (proj1 (proj2 D)) u j P H).
 - rewrite drop_ledger by (exact (proj1 (proj2 D)) || exact H).
   unfold ledger,tagged. replace (S u-1) with u by lia. reflexivity.
Qed.
End lin3e594_prefix.

Module lin3e594_pass.
Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e41_tow lin3e570_row lin3e573_order lin3e594_prefix.
Local Open Scope nat_scope.
Lemma partial_scan cl P gs r :
 Forall (fun g=>(4096<=g)%N) gs ->
 Forall (fun x=>(0<=x)%Z /\ LandG cl P (Z.to_N x))
    (removelast (trR (KR P) r (map gz gs))) ->
 CrossG [cl] P r gs.
Proof.
 intro H. revert r. induction H as [|g gs G F IH];intros r A;[exact I|].
 set (v:=(gz g+4*r-KR P)%Z).
 cbn [map trR] in A. fold v in A.
 assert (E:removelast (r::trR (KR P) v (map gz gs))=
    r::removelast (trR (KR P) v (map gz gs))) by (destruct gs;reflexivity).
 rewrite E in A. destruct (Forall_inv A) as [B W].
 split;[exact B|]. split;[exists cl;split;[left;reflexivity|exact W]|].
 exact (conj G (IH v (Forall_inv_tail A))).
Qed.
Definition paidSteps d r u j :=
 forall i,i<j -> let x:=valueAt d r u i in
 (0<=x)%Z /\ LandG (dcl d) (dP d) (Z.to_N x).
Theorem pass_to d r u j :
 LvD d -> records d r u j -> j<=u -> paidSteps d r u j ->
 CrossG [dcl d] (dP d) (rowIn d r u) (passGaps d r u j).
Proof.
 intros D R H W. apply partial_scan;[exact (proj2 (paid_gaps _ _ _ _ D R))|].
 rewrite (proj2 (scan_record _ _ _ _ D R H)).
 rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply W. lia.
Qed.
End lin3e594_pass.

Module lin3e594_walk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump Znumtheory lin3e9_unit lin3e9_inv lin3e15_cross lin3e41_tow lin3e570_row
 lin3e573_order lin3e594_prefix lin3e594_pass.
Local Open Scope nat_scope. Local Open Scope N_scope.
Definition across d r u j :=
 let P:=dP d in let Gs:=passGaps d r u j in
 forall s n G l0 rr, s<=2*LpN (S P) ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=rowIn d r u)%Z ->
 exists Bs s' n' Ge,
  s'<=2*LpN (S P) /\
  (Z.of_N Ge-Z.of_N (bOf (S P) s')=valueAt d r u j)%Z /\
  (map Z.of_N (rev Bs) ++ [Z.of_N (6+3*s'+n')] =
     Z.of_N (6+3*s+n) ::
       map (fun i=>KU P+6-3*valueAt d r u i)%Z (seq 0 j)) /\
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
     (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
  cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
     (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Theorem cross_paid d r u j :
 LvD d -> records d r u j -> (j<=u)%nat -> paidSteps d r u j -> across d r u j.
Proof.
 intros D R H W. intros s n G l0 rr S0b E. set (P:=dP d) in *. set (Gs:=passGaps d r u j) in *.
 pose proof (pass_to _ _ _ _ D R H W) as F. fold P Gs in F. rewrite <-E in F.
 destruct (scan_record _ _ _ _ D R H) as [V T]. fold P Gs in V,T.
 destruct D as (A & _ & (OK & Run & Small) & _). fold P in A.
 assert (C:clsOK [dcl d]).
 { intros c [<-|[]]. split;[exact OK|]. split;[lia|exact Run]. }
 destruct (eG_cross _ P C ltac:(lia) Gs s n G l0 rr S0b F)
    as (Bs & b & t & g & U & B & M & L).
 exists Bs,b,t,g. rewrite E,V in B. rewrite E,T,map_map in M. exact (conj U (conj B (conj M L))).
Qed.
End lin3e594_walk.

Module lin3e594_row.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump Znumtheory lin3e9_unit lin3e9_inv lin3e11_inv lin3e41_tow lin3e530_ledger
 lin3e570_row lin3e573_order lin3e594_prefix lin3e594_walk lin3e20_zone lin3e94_trunc.
Local Open Scope nat_scope. Local Open Scope N_scope.
Definition throughRow d r u j :=
 let P:=dP d in let Gs:=gapsOf P (rowList d r u) in
 forall s n G l0 rr, s<=2*LpN (S P) ->
 (Z.of_N G-Z.of_N (bOf (S P) s)=rowIn d r u)%Z ->
 exists Bs s' n' Ge,
  s'<=2*LpN (S P) /\
  (Z.of_N Ge-Z.of_N (bOf (S P) s')=valueAt d r u j)%Z /\
  (map Z.of_N (rev Bs) ++ [Z.of_N (6+3*s'+n')] =
     Z.of_N (6+3*s+n) ::
       map (fun i=>KU P+6-3*valueAt d r u i)%Z (seq 0 j)) /\
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
     (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
  cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
     (tc t1 *> [S0]^^(N.to_nat Ge) *> trailR (skipn j Gs) rr).
Lemma front_row d r u j :
 (j<=u/2)%nat ->
 firstn j (gapsOf (dP d) (rowList d r u))=passGaps d r u j.
Proof.
 intro J. unfold passGaps,saved,gapsOf,rowList,ledger.
 rewrite !firstn_map,firstn_seq94 by exact J. reflexivity.
Qed.
Theorem keep_suffix d r u j :
 (j<=u/2)%nat -> across d r u j -> throughRow d r u j.
Proof.
 intros J F s n G l0 rr B E.
 set (gs:=gapsOf (dP d) (rowList d r u)).
 assert (R:trailR gs rr=trailR (passGaps d r u j) (trailR (skipn j gs) rr)).
 { rewrite <-trailR_app,<-(front_row d r u j J). fold gs. rewrite firstn_skipn. reflexivity. }
 fold gs. rewrite R. exact (F s n G l0 _ B E).
Qed.
End lin3e594_row.

Module lin3e615_edit.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e281_clear lin3e582_path.
Local Open Scope nat_scope.
Definition settleGap (v:nat) (w:lev) : lev :=
 let '(gs,_,_) := w in (removelast gs++[N.of_nat v],None,None).
Fixpoint paidRows (v:nat) (z:list lev) : list lev :=
 match z with
 | [] => []
 | [w] => [settleGap v w]
 | w::t => w::paidRows v t
 end.
Lemma paid_cons v w t :
 t<>[] -> paidRows v (w::t)=w::paidRows v t.
Proof. destruct t;[contradiction|reflexivity]. Qed.
Lemma paid_leaf v P rs G a b :
 paidRows v [lvOf P (rs,G,a,b)]=[lvOf P (rs,N.of_nat v,None,None)].
Proof.
 cbn [paidRows settleGap lvOf]. rewrite removelast_last. reflexivity.
Qed.
Theorem change_token d ds row ss r v u :
 shortPath d ds row ss r ->
 let rows a:=zoneT (d::ds) (cleared (d::ds) (row::ss) r a) [] in
 paidRows v (rows u)=rows (N.of_nat (v+2)).
Proof.
 revert d row ss r. induction ds as [|f ds IH];intros d row ss r T;
 destruct row as [[[rs G] [g|]] [gf|]];try contradiction;
 destruct ss as [|s ss];try solve [exact (False_rect _ (proj2 T))].
 - cbn [cleared zoneT]. unfold empty_row. rewrite paid_leaf.
   replace (N.of_nat (v+2)-2)%N with (N.of_nat v) by lia. reflexivity.
 - cbn [cleared zoneT]. rewrite paid_cons by discriminate. f_equal.
   exact (IH f s ss _ (proj2 (proj2 T))).
Qed.
End lin3e615_edit.

Module lin3e625_shift.
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e224_rear lin3e526_path lin3e91_chain lin3e582_path lin3e525_relay lin3e525_bridge
 lin3e529_install lin3e9_ret lin3b2_rle lin3e610_shift lin3e13_turn lin3r_round lin3e615_edit lin3e529_join lin3e280_gap lin3e20_asc.
Local Open Scope nat_scope.
Local Opaque bigToken carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt lin3e540_touch.atDate level.
Theorem shift_again n Q R s x R0 Bs b c d ds row ss r p a :
 let k:=level n in let l:=freeLeft n (Fb1R (S n)) Q in
 let w:=newRows (d::ds) (row::ss) r p in
 roomAt n Q -> carryData k (20+8*Q+8) (S (S (3+2*Q))) s x ->
 shortPath d ds row ss r ->
 (2<=a)%N -> ge2 Bs -> (2<=b)%N -> c -[tm]->+ Walk l Bs b R0 ->
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
 [S0]^^(N.to_nat (bigToken s x-2)) *> den (rebuild (d::ds) (row::ss) r a R) 0inf ->
 exists last,c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows (N.to_nat (a-2)) w) last.
Proof.
 intros k l w Room Carry Short A Ge B Run Gap.
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 unfold w,newRows. rewrite (change_token _ _ _ _ _ _ _ Short).
 replace (N.of_nat (N.to_nat (a-2)+2)) with a by lia.
 rewrite <-(cleared_runs _ _ _ _ _ (upperP k)) in Gap.
 destruct (shift_room_word n (Fb1R (S n)) Q s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ R _
    Room Carry Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
End lin3e625_shift.

Module lin3e657_gap.
Import lin3e41_tow lin3e573_order lin3e9_unit.
Local Open Scope nat_scope.
Local Opaque valueAt KR KU lin3e570_row.rowIn.
Definition gapAt d r u i := Z.to_N (KR (dP d)+4-3*valueAt d r (u-1) i).
End lin3e657_gap.

Module lin3e662_split.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e11_inv lin3e570_row lin3e594_prefix lin3e594_row.
Local Open Scope nat_scope.
Local Opaque lin3e525_bridge.freeAt rowIn present.
Definition remainderRuns d r u h G a b t R :=
 let P:=dP d in let gs:=gapsOf P (rowList d r u) in
 runsZ P ((skipn h gs++[G],a,b)::t) R.
Lemma cut_runs d r u h G a b t R :
 let P:=dP d in h<=u/2 ->
 runsZ P (lvOf P (rowList d r u,G,a,b)::t) R=
 runsZ P [(passGaps d r u h,None,None)] (remainderRuns d r u h G a b t R).
Proof.
 intros P H.
 assert (A:forall xs ys T,trailRuns (xs++ys) T=trailRuns xs (trailRuns ys T)).
 { induction xs;intros;[reflexivity|]. cbn [trailRuns app]. rewrite IHxs. reflexivity. }
 rewrite <-(front_row _ _ _ _ H). unfold remainderRuns,P.
 cbn [runsZ lvOf runsA runsB]. rewrite <-A,app_assoc,firstn_skipn. reflexivity.
Qed.
Local Opaque lin3e227_relay.balanceAt lin3e223_place.upperP.
Local Transparent lin3e525_bridge.freeAt.
End lin3e662_split.

Module lin3e670_initial.
Import lin3e223_place lin3e504_hist lin3e257_measured lin3e259_index lin3e9_unit lin3e573_order lin3e505_clock lin3e257_forget.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e230_cost.thirdGap lin3e288_reserve.save lin3e39_inst.lamT lin3e39_inst.kapT
 lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e565_tail.thirdLength lin3e570_row.rowPrice
 lin3e550_first.firstPrice lin3e570_row.rowFund lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e502_date.first_date lin3h15_e504_hist.due lowD.
Definition rootEmpty k C :=
 C mod 2=0 /\ (valueAt (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C)<=AP (upperP k))%Z.
Lemma phase_blank C m G a b :
 ordinary C (m,G,a,b) -> C mod 2=0 -> a=None.
Proof.
 intros [H _] E. destruct a;[|reflexivity]. unfold lin3e259_index.clockAt in H.
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)).
 destruct b;cbn [phaseR] in H;lia.
Qed.
Local Transparent lowD.
End lin3e670_initial.

Module lin3e672_lean.
Import lin3e41_tow lin3e594_prefix lin3e227_upper lin3e573_order lin3e108_l1 lin3e103_asc lin3e657_gap lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e230_cost.thirdGap lin3e288_reserve.save lin3e39_inst.lamT lin3e39_inst.kapT
 lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e565_tail.thirdLength lin3e570_row.rowPrice
 lin3e550_first.firstPrice lin3e570_row.rowFund lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP.
Definition afterLean d r u h :=
 [(passGaps d r (S u) h++[sixGap (dP d)],@None N,@None N)].
Definition behindLean d r u h K R :=
 let D:=(tollL (dP d)-valueAt d r u h)%Z in
 leanRuns K (dP d-K-1) (Z.to_N (3*D+14)) (Z.to_N (Z.of_N (gapAt d r u h)-4*D-12)) R.
Definition walks P v z R w T :=
 forall X G,AscW P X v G z R (Z.to_N X) w T.
End lin3e672_lean.

Module lin3e672_return.
Import lin3e530_ledger lin3e594_prefix lin3e11_inv lin3e657_gap.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e230_cost.thirdGap lin3e288_reserve.save lin3e39_inst.lamT lin3e39_inst.kapT
 lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e565_tail.thirdLength lin3e570_row.rowPrice
 lin3e550_first.firstPrice lin3e570_row.rowFund lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP.
Lemma pass_more d r u h :
 passGaps d r u (S h)=passGaps d r u h++[gapAt d r u h].
Proof.
 unfold passGaps,saved,ledger,tagged,gapsOf.
 rewrite seq_S,!map_app. reflexivity.
Qed.
End lin3e672_return.

Module lin3e768_pass.
Import lin3e103_asc lin3e257_div lin3e525_tick lin3e672_lean lin3e30_carry lin3e227_upper.
Local Open Scope nat_scope.
Local Opaque token lin3e230_cost.thirdGap lin3e223_place.bigToken.
Definition backGap P x g := (Z.to_N (token P x g)-2)%N.
End lin3e768_pass.

Module lin3x71_child.
(* root_edge: the child is ready for every hit value Y with 15Y+16 <= 44*4^n (lin3e28_cert.cert_numC_sharp); root_room: the case 8Y+8 <= 23*4^n. *)
Import Individual62 lin3e36_deb lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk lin3e19_can lin3e19_cert lin3e28_cert
 lin3e582_route.
Local Open Scope Z_scope.
Theorem all_edge n a j k Y : 0<=Y -> 15*Y<44*4^Z.of_nat n ->
 lin3e580_sound.allGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true -> childReady n Y.
Proof. intros B T W P rho g H A R G E. exact (lin3e580_sound.all_sharp P n rho g Y a j k H A R G E B T W). Qed.
Theorem root_edge n a j k Y :
 0<=Y -> 15*Y+16<=44*4^Z.of_nat n ->
 winC n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true -> childReady n Y.
Proof.
 intros B T W. apply (all_edge n a j k Y B); [lia|]. unfold lin3e580_sound.allGate,lin3e273_merge.gate. rewrite W. reflexivity.
Qed.
Theorem root_room n a j k Y :
 0<=Y -> 8*Y+8<=23*4^Z.of_nat n ->
 winC n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true -> childReady n Y.
Proof.
 intros B T. apply (root_edge n a j k Y B). destruct n as [|n]; [change (4^Z.of_nat 0) with 1 in *;lia|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in * by lia. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n) ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3x71_child.

Module lin3h38_accept.
Import lin3e9_inv lin3e229_hit lin3e35_kap lin3e38_lvl lin3e270_range lin3e272_residue lin3e267_law lin3e580_sound lin3e581_range lin3e581_gate.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem upper_accepts ka i b c d :
 let j:=childH ka i in
 (6<=ka)%nat -> (2<=i)%nat -> (2*S j<=PbK ka)%nat -> (j<=PL ka 2)%nat ->
 b mod mZ j=residue ka j i -> c mod mZ j=residue ka j i ->
 let Y:=hitValue (sizeAt ka i) d (hitCost (sizeAt ka i) b c) in 0<=Y ->
 allGate (2*S (sizeAt ka i)+2) j j 0 (Z.to_N Y mod 4^N.of_nat (S j))=true.
Proof.
 intros j K I J U B C Y Y0.
 assert (E:Y mod mZ j=bill ka i mod mZ j)
   by exact (collision_residue ka i j b c d ltac:(lia) J U B C).
 assert (F:(Z.to_N (bill ka i mod mZ j)=(Z.to_N Y mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact Y0;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite <-F. exact (bill_gate ka i K I).
Qed.
End lin3h38_accept.

Module lin3h08_path.
Import Individual62 lin3e582_path lin3e223_eight lin3e230_enter lin3e500_amount lin3e9_unit lin3r_rules lin3b1_jump lin3e20_zone lin3e41_tow
 lin3e223_place lin3e224_rear lin3e222_child lin3e227_relay lin3e277_rows lin3e221_loop lin3h07_young.
Local Open Scope nat_scope.
Lemma open_upT n Fb R Q z c :
 let ka:=level n in let i:=17+8*Q in let t:=2+2*Q in
 freeAtT n Fb R Q z c ->
 exists u x Y, carryData ka (i+8) (S (S t)) u x /\
 (u<=2*LpN (S (upperP ka)))%N /\
 (Z.of_N Y-Z.of_N (bOf (S (upperP ka)) u)=balanceAt ka i t)%Z /\
 c=upAt (upperP ka) (freeLeftT n Fb Q) u x Y (denZ (upperP ka) z R).
Proof.
 intros ka i t. unfold freeAtT,freeLeftT. fold ka i t.
 destruct (Q <? first_dateT ka).
 - intros (_ & u & x & C & V & ->).
   exists u,x,(N.of_nat (afterChild ka (lin3e500_amount.saved_gap ka i t))).
   pose proof (proj1 C) as T. rewrite upperSize in T,V.
   refine (conj C (conj T (conj _ _))).
   + fold ka i t in V. lia.
   + unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
 - intros (_ & _ & _ & G & A & s & m & u & x & B & C & ->).
   assert (K:3<=ka) by (unfold ka,level;lia).
   pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
   pose proof (proj1 C) as T. rewrite upperSize in D,T.
   exists u,x,(N.of_nat (afterChild ka (newGap ka (nextEight i) (twoExtra t) s m))).
   refine (conj C (conj T (conj _ _))).
   + fold ka i t in D. lia.
   + unfold ascent,upAt. rewrite upperSize,Nat2N.id,lin3d31_orbit.phiO_N. reflexivity.
Qed.
Definition atShortT n Fb R Q ds ss dst :=
 let ka:=level n in let i:=17+8*Q in let t:=2+2*Q in
 exists u x, carryData ka (i+8) (S (S t)) u x /\
 stopped_rows ds ss (balanceAt ka i t) u x (freeLeftT n Fb Q) R dst.
Theorem path_stopT n Fb R Q d ds row t c :
 let ka:=level n in
 dP d=upperP ka ->
 shortPath d ds row t (balanceAt ka (17+8*Q) (2+2*Q)) ->
 freeAtT n Fb R Q (zoneT (d::ds) (row::t) []) c ->
 exists dst, c -[tm]->+ dst /\ atShortT n Fb R Q (d::ds) (row::t) dst.
Proof.
 intros ka E H F.
 destruct (open_upT _ _ _ _ _ _ F) as (u & x & Y & A & B & C & ->).
 pose proof (shortPath_sound _ _ _ _ _ H) as Run. unfold run_rows in Run.
 rewrite E in Run.
 destruct (Run u x Y B C (freeLeftT n Fb Q) R) as (dst & P & D).
 exists dst. split;[exact P|exists u,x;auto].
Qed.
End lin3h08_path.
