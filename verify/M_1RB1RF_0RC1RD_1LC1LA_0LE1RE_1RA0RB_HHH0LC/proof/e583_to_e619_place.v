(* 12 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e221_to_e613_wide e224_to_e483_uniform
 e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e261_to_e355_merge e279_to_h90_tick e27_to_e38_up
 e27_to_xv8_fall e313_to_e593_input e343_to_e695_law e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e491_to_e706_join e499_to_e512_hit
 e503_to_e538_tests e522_to_e566_weight e536_to_e564_small e544_to_h24_row e547_to_h17_limit e549_to_i12_two e558_to_h89_step e570_to_e617_path
 e84_to_zq_form.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e583_frame.
Import Individual62 lin3e514_deficit lin3e555_age lin3e476_step lin3e559_prefix lin3e572_depth lin3e572_real lin3e572_frame lin3e583_pass
 lin3e583_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e554_guard.upperValue ageValue.
Local Transparent lin3e257_exit.exitR.
Lemma route_second_path k x h j b e w :
 routeDepth (secondData k x) (firstSeed k j) h b e w ->
 routeActions (upstairs k) (ageBase k) 0 h false (jump_at k) (firstAbove k j) b e w.
Proof.
 unfold routeDepth. cbv beta iota zeta delta [desc base height secondData].
 rewrite input_second,size_second,seed_second. exact (fun H=>H).
Qed.
End lin3e583_frame.

Module lin3e602_plan.
Import Individual62 lin3e223_place lin3e540_blocks lin3e540_touch lin3e558_action lin3e582_flow lin3e583_pass.
Lemma prefix_actions k Q q a p z b e w :
 schedule k Q q a p z b e w ->
 routeActions (upperP k) (atDate k) Q q a p z b e w.
Proof.
 revert Q a p z. induction q as [|q IH];intros Q a p z T;[exact T|].
 destruct T as (g & h & t & V & A).
 exists g,h,t. exact (conj (include_action _ _ _ _ _ _ _ _ (proj2 (act_visit _ _ _ _ _ _ _ _) V))
     (IH _ _ _ _ A)).
Qed.
End lin3e602_plan.

Module lin3e614_seed.
Import Individual62 lin3e42_fast lin3e227_upper lin3e525_tick lin3e41_tow lin3e261_birth lin3e34_tr lin3e41_cyc lin3e537_cross lin3e572_start
 lin3e582_flow.
Definition merged P x u :=
 [lvOf P (mgS P x [] (Z.to_N (u-tollL P)))].
Lemma paid_child d u :
 seedRoom d u -> readyGap d (seedRow d u).
Proof.
 intros [_ H]. split;[reflexivity|].
 change ((4100<=Z.to_N (u-tollL (dP d)))%N /\
   (MRof (dP d) (dM d)+4<=Z.of_N (Z.to_N (u-tollL (dP d))))%Z).
 lia.
Qed.
Lemma birth d u a p :
 RegA (dP d) -> seedRoom d u ->
 routeAt (dP d) u a p [] a p (singleton (dP d) u).
Proof.
 intros R [L H]. apply ascendAt. refine (rise_sound _ _ _ _ _). apply RiseTop;[pose proof (proj1 (proj1 R));lia|lia|lia].
Qed.
Theorem paid_merge d u x a p :
 seedRoom d u -> loneAdmission d x ->
 routeAt (dP d) x a p (singleton (dP d) u) a p (merged (dP d) x u).
Proof.
 intros U (B & X). apply ascendAt. refine (rise_sound _ _ _ _ _).
 exact (RiseMerge d x [] (Z.to_N (u-tollL (dP d))) [] B (paid_child d u U) X).
Qed.
End lin3e614_seed.

Module lin3e614_gate.
Import lin3e20_zone lin3e536_flow lin3e41_tow lin3e42_fast lin3e570_row lin3e570_slots lin3e570_lift lin3e570_block lin3e570_chain lin3e572_start
 lin3e572_short lin3e566_core lin3e583_pass lin3e583_lift lin3e583_block lin3e261_birth lin3e413_seed lin3e614_save lin3e614_seed.
Theorem wide_row_gate d r h v f :
 let P:=dP d in let u:=sentAt d r (localDate h) (N.of_nat v) in
 RegA P -> dP f=Pnx P -> RegA (dP f) -> LvD f ->
 routePaid d r h -> wideCredit P v ->
 routeGate d r (localDate h) (N.of_nat v) /\ seedRoom f u /\ ~narrowSeed (Pnx P) u.
Proof.
 intros P u R E RF D (F & L) Y. set (t:=localDate h) in *.
 destruct (price_cap d r t (F t ltac:(lia))) as [A _].
 destruct (price_cap d r (S t) (F (S t) ltac:(lia))) as [B U].
 destruct (save_room P v (rowPrice d r t) (rowPrice d r (S t))
    (rowPrice d r (t+3)) (feeAt d r t) R Y A B U (proj1 L) (proj1 (proj2 L)))
    as (G & N & M).
 split;[exact (conj F (conj L G))|]. split;[|exact N].
 apply (seed_upper f u RF D). rewrite E. exact M.
Qed.
Theorem wide_child d r v f z a p :
 let P:=dP d in let u:=sentAt d r 5 (N.of_nat v) in
 RegA P -> dP f=Pnx P -> RegA (dP f) -> LvD f ->
 routePaid d r 0 -> wideCredit P v -> emptySlots d r 5 (N.of_nat v) z [] ->
 seedRoom f u /\ ~narrowSeed (Pnx P) u /\
 exists w,routeActions P (rowIn d r) 5 4 a p z a p w /\
 overRow d r 0 w (singleton (Pnx P) u).
Proof.
 intros P u R E RF D L Y T.
 destruct (wide_row_gate d r 0 v f R E RF D L Y) as (G & M & N).
 pose proof (birth f u a p RF M) as C. rewrite E in C.
 destruct (route_four d r 5 _ z a p [] a p _ R eq_refl G T C) as (w & A & B).
 split;[exact M|]. split;[exact N|]. exists w. split;[exact A|].
 unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv d r 0 L))). exact B.
Qed.
End lin3e614_gate.

Module lin3e614_route.
Import lin3e20_zone lin3e536_flow lin3e41_tow lin3e42_fast lin3e537_cross lin3e570_row lin3e570_slots lin3e570_lift lin3e570_ready lin3e570_chain
 lin3e583_pass lin3e583_block lin3e583_chain lin3e261_birth lin3e614_save lin3e614_seed lin3e614_gate.
Theorem wide_route d r v f z a p :
 let P:=dP d in let u:=sentAt d r 5 (N.of_nat v) in let x:=childClock d r 0 in
 RegA P -> dP f=Pnx P -> RegA (dP f) -> loneAdmission f x ->
 (forall i,i<=1 -> routePaid d r i) -> wideCredit P v ->
 emptySlots d r 5 (N.of_nat v) z [] ->
 seedRoom f u /\ ~narrowSeed (Pnx P) u /\
 exists w,routeActions P (rowIn d r) 5 8 a p z a p w /\
 overRow d r 1 w (merged (Pnx P) x u).
Proof.
 intros P u x R E RF A L Y T.
 destruct (wide_child d r v f z a p R E RF (proj1 (proj1 A)) (L 0 ltac:(lia)) Y T)
   as (U & N & s & Run & Slots).
 pose proof (paid_merge f u x a p U A) as C. rewrite E in C.
 destruct (route_one d r 0 s _ a p a p _ R L Slots C) as (w & W & V).
 split;[exact U|]. split;[exact N|]. exists w. split;[|exact V].
 exact (route_join P (rowIn d r) 5 4 4 a p z a p s a p w Run W).
Qed.
End lin3e614_route.

Module lin3e615_leaf.
Import lin3e20_zone lin3e213_train lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e551_read lin3e552_start lin3e558_quiet lin3e569_track
 lin3e570_row lin3e570_slots lin3e570_lift lin3e552_scan lin3e93_sweep lin3e614_save lin3e615_edit lin3e227_room lin3e214_end lin3e216_room.
Local Opaque p4.
Lemma credit_stock d v :
 RegA (dP d) -> LvD d -> wideCredit (dP d) v ->
 (B0of (dP d) (dM d)<=Z.of_N (N.of_nat v))%Z.
Proof.
 intros R D U. apply large_B0;[exact R|exact (max_width d D)|].
 set (P:=dP d) in *. unfold wideCredit in U.
 assert (L:6+(P+P)<=4+PEof (Pnx P)) by (unfold PEof,Pnx;lia).
 pose proof (Z.le_trans _ _ _ (compare_p4 _ _ L) U) as T.
 rewrite !p4plus in T. change (p4 6) with 4096%Z in T.
 pose proof (four_pos (P+P)) as M. rewrite p4plus in M. lia.
Qed.
Theorem paid_slots d r z w v :
 RegA (dP d) -> LvD d -> wideCredit (dP d) v ->
 present d r 4 z -> observed (dP d) (rowIn d r 4) z w -> tl w=[] ->
 emptySlots d r 5 (N.of_nat v) (paidRows v w) [].
Proof.
 intros R D U A O T.
 pose proof (credit_stock d v R D U) as M.
 assert (V:observed (dP d) (rowIn d r 4) z (paidRows v w) /\
    stocked (dP d) (dM d) (paidRows v w) /\
    (exists m,visible (paidRows v w)=(m,N.of_nat v,None,None)) /\ tl (paidRows v w)=[]).
 { pose proof (proj2 (proj1 A)) as H.
   remember (dP d) as P. remember (rowIn d r 4) as x.
   destruct O as [G a|f rs G b t F g c u E B|f rs G g b t F c u E B].
   - unfold exactCount in H. discriminate.
   - unfold exactCount in H. rewrite visible_row in H. cbn [spare] in H. lia.
   - change (u=[]) in T. subst u. rewrite paid_leaf.
     split;[exact (keeping _ _ f _ _ _ _ _ _ _ _ E B)|].
     split;[apply give_stock;exact M|]. rewrite visible_row.
     split;[eexists;reflexivity|reflexivity]. }
 destruct V as (Y & S0a & W & E).
 pose proof (hold_row d r 4 z _ (proj1 (proj2 D)) A Y S0a) as B.
 exact (conj B (conj (row_clock _ _ _ _ _ B W) E)).
Qed.
End lin3e615_leaf.

Module lin3e615_root.
Import Individual62 lin3e223_place lin3e227_start lin3e476_step lin3e540_entry lin3e540_touch lin3e546_gate lin3e549_bounds lin3e550_first
 lin3e558_chain lin3e559_bill lin3e559_entry lin3e560_gap lin3e572_depth lin3e572_frame lin3e572_real lin3e578_head lin3e582_flow lin3e583_frame
 lin3e583_pass lin3e595_calls lin3e595_handoff lin3e602_plan lin3e551_gap lin3e578_gap lin3e614_lift lin3e614_tower lin3e614_save lin3e615_edit
 lin3e555_age lin3e514_deficit.
Lemma resume_paid k h z v :
 resumeAt k h z -> List.tl z<>[] ->
 resumeAt k h (paidRows v z) /\ List.tl (paidRows v z)=paidRows v (List.tl z).
Proof.
 intros ((rs & G & a & b & t & -> & B) & S0 & H) N.
 change (t<>[]) in N. rewrite paid_cons by exact N. split;[|reflexivity].
 split;[|exact (conj S0 H)]. exists rs,G,a,b,(paidRows v t). exact (conj eq_refl B).
Qed.
Definition plans k j h p e (post:list lin3e20_zone.lev -> Prop) :=
 exists z w,routeActions (upperP k) (atDate k) 0 (callDate h) true (firstHeight k) (zStart k j) true p z /\
 routeAt (upperP k) (atDate k (callDate h)) true p z false e w /\ post w.
End lin3e615_root.

Module lin3e619_balance.
Import lin3e230_cost lin3e41_tow lin3e537_cross lin3e261_birth lin3e19_cert lin3e27_law lin3e34_tr lin3e41_cyc lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e93_sweep.p4 debc U16' tollL.
Definition savedWord P x u := gBS P x [] (Z.to_N (u-tollL P)).
Definition mergeFee P x :=
 tollL P+4+MRof P x+Z.of_nat (debc (2*P+3))+U16' P.
Lemma mr_mono P x y : x<=y -> MRof P x<=MRof P y.
Proof.
 intro H. assert (A:0<=128*4^Z.of_nat P) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ A H). unfold MRof. lia.
Qed.
Lemma exact_word P x u :
 0<=u-tollL P -> MRof P x+4<=u-tollL P ->
 Z.of_N (savedWord P x u)=u-tollL P-4-MRof P x.
Proof.
 intros B H. unfold savedWord,gBS. rewrite (Z2N.id _ B).
 change (last (newL P x []) 0) with x. unfold MRof in *.
 rewrite Z2N.id by lia. lia.
Qed.
Theorem merge_balance d x u :
 seedRoom d u -> loneAdmission d x ->
 thirdGap (dP d) (savedWord (dP d) x u)=u-mergeFee (dP d) x.
Proof.
 intros [_ B] A. pose proof (mr_mono (dP d) x (dM d) (proj2 (proj1 (lone_range d x A)))).
 unfold thirdGap,mergeFee. rewrite exact_word by lia. lia.
Qed.
End lin3e619_balance.

Module lin3e619_guard.
Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e41_tow lin3e42_fast lin3e525_tick lin3e537_cross lin3e582_route lin3e561_cash lin3e93_sweep
 lin3e261_birth lin3e271_full lin3e619_balance.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL savedWord train_cost mergeFee.
Lemma pair_hit d x y z :
 RegA (dP d) -> loneAdmission d x -> budgeted d y [] ->
 hitValue (dP d) z (Z.of_N (train_cost (dP d) x y))=hitY (dP d) x y z.
Proof.
 intros R A B. pose proof (proj1 (proj2 (lone_range _ _ A))) as X.
 assert (Y:0<=y) by exact (credited _ _ _ B).
 rewrite (train_price _ _ _ (proj1 B) X Y). exact (hit_closed _ _ _ _ (proj1 R)).
Qed.
Definition hitReady P h :=
 0<=h /\ 2*h<=5*4^Z.of_nat (2*S P+2) /\ childReady (2*S P+2) h.
Lemma pair_route d x y z :
 RegA (dP d) -> loneAdmission d x -> budgeted d y [] ->
 (route (dP d) z (train_cost (dP d) x y) <-> hitReady (dP d) (hitY (dP d) x y z)).
Proof.
 intros R A B. unfold route. rewrite (pair_hit _ _ _ _ R A B). reflexivity.
Qed.
Definition shortInterval P x u :=
 mergeFee P x<=u /\ 2*u<2*mergeFee P x+p4 (S (Pnx P)).
Lemma interval_exact d x u :
 seedRoom d u -> loneAdmission d x ->
 let h:=thirdGap (dP d) (savedWord (dP d) x u) in
 (0<=h /\ 2*h<p4 (S (Pnx (dP d))) <-> shortInterval (dP d) x u).
Proof.
 intros S0 A. rewrite (merge_balance _ _ _ S0 A). unfold shortInterval. lia.
Qed.
End lin3e619_guard.

Module lin3e619_cut.
Import lin3e20_zone lin3e213_train lin3e93_sweep lin3e619_balance lin3e619_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL savedWord lin3e271_full.train_cost mergeFee lin3e229_hit.hitY
 lin3e229_hit.hitValue lin3e230_cost.thirdGap.
Definition shortEnd P x := mergeFee P x+2*p4 (Pnx P).
Lemma short_exact P x u : shortInterval P x u <-> mergeFee P x<=u<shortEnd P x.
Proof. unfold shortInterval,shortEnd. rewrite fourS. lia. Qed.
End lin3e619_cut.

Module lin3e619_fee.
Import lin3e213_train lin3e230_cost lin3e41_tow lin3e42_fast lin3e537_cross lin3e93_sweep lin3e619_balance lin3e297_threshold lin3e214_end.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL savedWord lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 thirdGap lin3e35_kap.P0K.
Lemma fee_bounds f x : RegA (dP f) -> loneAdmission f x ->
 let P:=dP f in 0<mergeFee P x<=3072*p4 (P+P).
Proof.
 intros R A P. destruct (proj2 (lone_range _ _ A)) as [X L].
 pose proof (merge_floor _ _ R X) as F.
 pose proof (cost_merge _ _ R L) as G.
 destruct (cost_child _ R) as (_ & H & B).
 destruct (costs_positive _ (proj1 R)) as [K T].
 rewrite <-p4plus in G,B. pose proof (four_pos (P+P)).
 unfold mergeFee,P. lia.
Qed.
End lin3e619_fee.

Module lin3e619_place.
Import lin3e41_tow lin3e525_tick lin3e537_cross lin3e261_birth lin3e614_seed lin3e34_tr lin3e41_cyc lin3e227_upper lin3e525_raw lin3e271_full
 lin3e619_balance.
Local Opaque lin3e93_sweep.p4 lin3e19_cert.debc lin3e27_law.U16' tollL.
Definition readyPair P x y u :=
 [lvOf P ([y],sixGap P,Some (train_cost P x y),Some (savedWord P x u))].
Lemma stock_merge d x u :
 seedRoom d u -> loneAdmission d x ->
 readyGap d ([],ownS (dP d) x [],None,Some (savedWord (dP d) x u)).
Proof.
 intros Seed ((D & U & L) & M).
 exact (proj2 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z x []
    (Z.to_N (u-tollL (dP d))) [] (paid_child d u Seed) L M)).
Qed.
Theorem arm_pair d x y u :
 seedRoom d u -> loneAdmission d x -> budgeted d y [] ->
 Rise (dP d) y (merged (dP d) x u) (readyPair (dP d) x y u) /\
 (4100<=train_cost (dP d) x y)%N.
Proof.
 intros Seed A B. pose proof (stock_merge _ _ _ Seed A) as H.
 split.
 - exact (RisePlace d y [] (ownS (dP d) x []) (Some (savedWord (dP d) x u)) [] B H).
 - destruct B as (D & U & L).
   exact (proj2 (proj2 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z y [] (ownS (dP d) x [])
    (Some (savedWord (dP d) x u)) [] H L))).
Qed.
End lin3e619_place.
