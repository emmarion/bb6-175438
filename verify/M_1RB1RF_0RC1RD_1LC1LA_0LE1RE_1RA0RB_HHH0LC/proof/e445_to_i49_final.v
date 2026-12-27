(* 43 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 c1_to_z09_cross d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e103_to_xv8_ftr e105_to_e107_skel e110_to_h08_path
 e111_to_e612_bound e12_to_e40_clsx e17_to_f74_low e184_to_e227_upper e185_to_e650_third e208_to_e371_end e221_to_e613_wide e224_to_e483_uniform
 e227_to_e335_child e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e259_to_i38_budget e267_to_e581_range e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e305_to_e311_small e309_factors_to_numbers e30_to_e40_chk
 e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e40_to_e108_tow
 e424_to_e581_prices e426_to_f44_endv e437_to_e566_core e472_to_e741_even e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight
 e544_to_h24_row e547_to_h17_limit e549_to_i12_two e554_to_e596_marker e558_to_h89_step e565_to_exv_law e569_to_e597_land e570_to_e617_path
 e577_block_to_depth e577_to_h36_gate e583_to_e619_place e585_to_e684_depth e586_to_e762_edge e589_to_e622_adj e598_to_e622_money e629_to_e636_short
 e630_to_e674_lift e639_to_h12_origin e645_to_x17_dig e674_to_i47_put e678_to_e716_rear e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form
 m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e445_end.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e27_geo lin3e316_cross lin3e227_upper lin3e257_measured
 lin3e323_land.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma gap_paid P G x :
 0<=tollL P -> KR P+tollL P+4104<=Z.of_N G -> 0<=x ->
 0<=gz G+4*x-KR P /\ 0<=gz G+4*x-KR P-tollL P.
Proof. unfold gz. intros. lia. Qed.
End lin3e445_end.

Module lin3e619_join.
Import Individual62 lin3e617_path lin3e550_first.
Local Opaque lin3e93_sweep.p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e230_cost.thirdGap.
Lemma earlier_clock ds i j : i<=j -> clockAt ds i<=clockAt ds j.
Proof.
 intro A. replace j with (i+(j-i)) by lia. rewrite clock_ticks. lia.
Qed.
Lemma paid_prefix ds i j : i<=j -> due ds j -> due ds i.
Proof.
 intro A. induction ds as [|[d r] ds IH];[trivial|].
 intros [B V]. split;[|exact (IH V)]. intros x H.
 exact (B x (Nat.le_trans _ _ _ H (earlier_clock ds _ _ A))).
Qed.
End lin3e619_join.

Module lin3e630_paid.
Import Individual62 lin3e626_kind lin3e615_edit lin3e552_start lin3e552_scan lin3e552_keep lin3e569_track lin3e570_row lin3e570_lift lin3e41_tow
 lin3e42_fast lin3e288_class lin3e227_room lin3e274_return lin3e213_train lin3e216_room lin3e20_zone lin3e558_quiet lin3e551_read lin3e34_tr.
Lemma settle_ledger P l c r h w v :
 onLedger P l c r h w -> h mod 2=1 -> List.tl w=[] ->
 onLedger P l c r h (paidRows v w) /\ visible (paidRows v w)=(h/2,N.of_nat v,None,None).
Proof.
 intros [(rs & G & a & b & t & -> & S0 & L & U & T) E] H F.
 change (t=[]) in F. subst t. unfold exactCount in E. rewrite visible_row in E.
 pose proof (Nat.div_mod h 2 ltac:(lia)).
 destruct a;cbn [spare] in E;[lia|].
 rewrite paid_leaf. split.
 - split.
   + exists rs,(N.of_nat v),(@None N),(@None N),(@nil lev). split;[reflexivity|]. exact (conj S0 (conj L (conj U T))).
   + unfold exactCount. rewrite visible_row. exact E.
 - rewrite visible_row. replace (length rs) with (h/2) by lia. reflexivity.
Qed.
Lemma after_payment d r h z w v p :
 let P:=dP d in
 RegA P -> LvD d -> h mod 2=1 -> present d r (h-1) z ->
 observed P (rowIn d r (h-1)) z w -> List.tl w=[] ->
 payBand p (S (Pnx P)) v ->
 emptySlots d r h (N.of_nat v) (paidRows v w) [].
Proof.
 intros P R D H [[A B] C] O T [Y U].
 assert (N:z<>[]) by (destruct A as (rs & G & a & b & t & -> & _);discriminate).
 pose proof (conj (keep_record _ _ _ _ _ _ _ (proj1 (proj2 D)) A O)
   (keep_count _ _ _ _ _ N B O)) as M.
 replace (S (h-1)) with h in M by (clear - H;pose proof (Nat.div_mod h 2 ltac:(lia));lia).
 destruct (settle_ledger _ _ _ _ _ _ v M H T) as [L F].
 split.
 - split;[exact L|]. unfold stocked. rewrite F.
   change (B0of P (dM d)<=Z.of_N (N.of_nat v))%Z.
   apply large_B0;[exact R|exact (max_width d D)|].
   pose proof (lin3e274_return.next_scale P).
   pose proof (compare_p4 (S (Pnx P)) (p+S (Pnx P)) ltac:(lia)).
   pose proof (four_pos P). nia.
 - split;[exact F|]. destruct w as [|x [|y t]];try reflexivity;discriminate.
Qed.
End lin3e630_paid.

Module lin3e638_slots.
Import lin3e20_zone lin3e41_tow lin3e570_row lin3e558_quiet lin3e619_place lin3e619_short lin3e544_head lin3e530_ledger lin3e551_read lin3e569_track.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e583_four.initialBill.
Lemma armed_present d r u z :
 let g:=rowIn d r in let P:=dP d in
 armed d u (g 0) (g 1) (g 2) z ->
 present d r 2 (readyPair P (g 0) (g 1) u).
Proof.
 intros g P (_ & Seed & A & B & S0 & _).
 split.
 - split.
   + unfold readyPair. eexists. eexists. eexists. eexists. exists (@nil lev).
     split;[reflexivity|]. split;[exact (proj1 (budget_solid _ _ _ (proj1 S0)))|].
     split;[|split;[exact (le_S _ _ (le_n _))|exact (le_n _ )]].
     change ([g 1]=[tagged (dlam d) (dkap d) r 2 0]).
     rewrite (first_tagged _ _ _ (proj1 (proj2 (proj1 B))) 1). reflexivity.
   + unfold readyPair,exactCount. rewrite visible_row. reflexivity.
 - unfold readyPair. apply read_stock.
   exact (conj eq_refl (proj2 (arm_pair _ _ _ _ Seed A B))).
Qed.
End lin3e638_slots.

Module lin3e638_origin.
Import lin3e221_loop lin3e617_path lin3r_rules lin3e626_kind lin3e615_edit lin3e20_zone lin3e41_tow lin3e42_fast lin3e584_row lin3e584_plan lin3b2_rle
 lin3e631_shape lin3e570_row lin3e570_lift lin3e630_paid lin3e619_join lin3e605_dispatch lin3e629_move lin3e636_base lin3e638_slots.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows paidRows clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall rowIn lin3e634_pass.marked emptySlots lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund widthBudget payBand
 altitude amount lin3e583_four.initialBill nextKind nextSize.
Section Far. Context {ic:lin3e476_step.Far}.
Definition postShort n D d r s p rho b c :=
 let P:=dP d in let q:=S (Pnx P) in
 widthBudget s p q (S b) /\ rho<4 /\
 exists R v t,suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\
 payBand p q v /\ emptySlots d r 3 (N.of_nat v) t [] /\
 clockState n D P (rowIn d r) R 3 t c.
End Far.
End lin3e638_origin.

Module lin3e639_end.
Import lin3e550_first lin3e617_path lin3e626_clock lin3e639_limit lin3e639_edge.
Local Opaque lin3e83_law.pK firstPrice clockAt lin3e637_depth.horizon.
Lemma seven_clock D x : length D=3 -> firstPrice 7 x ->
 clockAt D 10=829 /\ 10<=x-clockAt D 10<=13 /\ clockAt D 11=893 /\
 forall m, clockAt D m<=x <-> m<=10.
Proof.
 intros L X. pose proof (seven_limit x X) as B.
 assert (T:forall m,clockAt D m+3=64*(m+3)) by
    (intro m;rewrite caller_clock,L;reflexivity).
 pose proof (T 10). pose proof (T 11).
 split;[lia|]. split;[lia|]. split;[lia|]. intro m. pose proof (T m). lia.
Qed.
Definition atDepth D a m :=
 match a with 0=>clockAt D m | S b=>need D b m end.
Theorem last_funded_age D a m x :
 length D=3 -> firstPrice (a+7) x ->
 (atDepth D a m<=x <-> m<=10).
Proof.
 intros L X. destruct a as [|b].
 - exact (proj2 (proj2 (proj2 (seven_clock D x L X))) m).
 - replace (S b+7) with (b+8) in X by lia. exact (final_horizon D b m x L X).
Qed.
End lin3e639_end.

Module lin3e642_call.
Import lin3e565_tail lin3e572_depth lin3e573_guard lin3e550_first lin3e584_row lin3e584_plan lin3e597_cut lin3e583_depth lin3e642_pay lin3e583_block
 lin3e642_clock lin3e641_early lin3e601_four lin3e617_path lin3e572_real lin3e619_join.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque profile amount altitude lin3e641_seed.bound_age lin3e586_orbit.accountAt visits_left routePaid.
Definition frameRows k : chain :=
 [(desc (secondData k 0),base (secondData k 0));
  (desc (thirdData k 0),base (thirdData k 0));
  (profile k 0,amount k 0)].
Lemma link_paid I f g :
 routeLink I f g -> forall i,i<=limit g -> routePaid (desc f) (base f) i.
Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & T & _). exact T. Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
Lemma full_frame k a :
 k=a+7 -> due (frameRows k) (visits_left a).
Proof.
 intro E. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (first_links k x y (nextHeight k+3) ltac:(lia) X Y (le_n _)) as A.
 destruct (third_room k a x y E X Y) as [U V].
 change (visits_left (S (S a))<=thirdLength x) in U.
 change (visits_left (S a)<=thirdLength y) in V.
 unfold frameRows. cbn [due clockAt]. rewrite <-!last_age.
 split.
 - intros i H. exact (link_paid _ _ _ (A 0 ltac:(lia)) i (Nat.le_trans _ _ _ H U)).
 - split.
   + intros i H. exact (link_paid _ _ _ (A 1 ltac:(lia)) i (Nat.le_trans _ _ _ H V)).
   + exact (conj (fourth_routes k a E) I).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
End lin3e642_call.

Module lin3e643_named.
Import lin3e41_tow lin3e20_zone lin3e566_weight lin3e570_row lin3e570_ready lin3e573_order lin3e583_block lin3e643_chain lin3e642_call lin3e601_four
 lin3e584_plan lin3e572_depth lin3e573_guard lin3e437_six lin3e572_real lin3e572_frame lin3e579_capital lin3e583_depth lin3e584_cash lin3e598_upper
 lin3e555_age lin3e554_source lin3e566_law lin3e595_mass lin3e549_normal lin3e549_curve lin3e514_deficit lin3e597_cut lin3e598_cash lin3e550_first
 lin3e578_four lin3e565_tail.
Local Opaque lin3e584_row.profile amount capital.
Lemma next_name I x y :
 routeLink I x y -> 1<=limit y -> (0<cash x)%Z ->
 Pnx (dP (desc x))=dP (desc y) /\
 childClock (desc x) (base x)=rowIn (desc y) (base y) /\ (0<cash y)%Z.
Proof.
 intros L H B. pose proof (route_cash I x y L H) as U.
 destruct L as ((P & S0 & K) & A & _ & _ & _ & _ & _ & _ & T & _).
 split;[symmetry;exact P|]. split.
 - unfold childClock,rowIn,childTerm. rewrite A,S0,K. reflexivity.
 - rewrite U. exact (child_positive _ _ _ (proj1 (proj2 (route_lv _ _ _ (T 0 ltac:(lia))))) B).
Qed.
Lemma three_names I x y z :
 routeLink I x y -> routeLink I y z -> 1<=limit y -> 1<=limit z ->
 (0<cash x)%Z ->
 named [(desc x,base x);(desc y,base y);(desc z,base z)]
   (dP (desc x)) (rowIn (desc x) (base x)).
Proof.
 intros A B H J P. destruct (next_name _ _ _ A H P) as (E & F & U).
 destruct (next_name _ _ _ B J U) as (G & K & V).
 exact (conj eq_refl (conj eq_refl (conj P (conj E (conj F (conj U
    (conj G (conj K (conj V Logic.I))))))))).
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e9_inv.mZ lin3e516_order.odd_at
 lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
Local Transparent capital.
Theorem frame_named k :
 6<=k -> named (frameRows k) (upstairs k) (ageBase k).
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _)) as T.
 assert (B:(0<cash (secondData k x))%Z).
 { change (0<capital (secondD k) (initialUpper k))%Z.
   unfold capital. rewrite scale3_here,offset3_here,initial_mass by lia.
   unfold regularPrice. rewrite Z.pow_0_r,Z.mul_1_l. exact (base_positive k ltac:(lia)). }
 assert (L:1<=thirdLength x) by (pose proof (proj1 Y);pose proof (proj1 (proj2 Y));lia).
 assert (M:1<=thirdLength y) by (pose proof (regular_span k x y K X Y);lia).
 pose proof (three_names _ (secondData k x) (thirdData k x) (fourthData k y)
    (T 0 ltac:(lia)) (T 1 ltac:(lia)) L M B) as H.
 rewrite <-(initial_plan k y 0 0) in H.
 rewrite <-size_second,<-input_second. exact H.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e9_inv.mZ lin3e516_order.odd_at
 lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
End lin3e643_named.

Module lin3e643_bridge.
Import lin3e221_loop lin3e626_kind lin3e584_row lin3e584_plan lin3e91_chain lin3e638_origin lin3e642_pay lin3e642_call lin3e643_chain lin3e643_named.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e617_path.clockAt lin3e629_hit.digitAt lin3e540_touch.atDate
 lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund
 lin3e631_shape.widthBudget payBand amount lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e570_row.rowIn
 lin3e640_stop.atTen lin3e640_stop.lastPrices lin3e637_depth.horizon altitude nextKind nextSize postShort.
Lemma frame_len k : length (frameRows k)=3.
Proof. reflexivity. Qed.
Local Opaque frameRows.
End lin3e643_bridge.

Module lin3e650_root.
Import lin3e221_loop lin3e549_bounds lin3e617_path lin3e41_tow lin3e570_row lin3e627_arrive lin3e91_chain lin3e569_track lin3e647_cut lin3e627_scan
 lin3e627_cost lin3e627_root lin3e437_six lin3e554_source lin3e550_first lin3e595_calls lin3e636_base lin3e650_second lin3e632_row.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e584_plan.amount lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e584_plan.altitude
 lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e584_row.profile lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper
 lin3e554_guard.upperValue rowIn rowList secondD firstPrice.
Local Transparent present.
Lemma no_caller P f z C g j t :
 callers [] P f z C g j t -> z=t.
Proof. intro H. inversion H. reflexivity. Qed.
Definition callerState n D d r := clockState n D (dP d) (rowIn d r).
Definition hasLimit n D d r m :=
 capped n (length D) (visitDate D) d r m (callerState n D d r).
Theorem root_limit n x :
 let k:=level n in
 6<=k -> firstPrice k x -> hasLimit n [] (secondD k) (initialUpper k) x.
Proof.
 intros k K X. split;[exact (clock_visits n [] _ _ x x K X (le_n _) I)|].
 intros R w c (s & Head & C & Free) [P _].
 pose proof (no_caller _ _ _ _ _ _ _ C) as Eq.
 destruct (ledger_shape _ _ _ _ _ _ P) as (G & a & b & t & E & _). rewrite E in Eq.
 destruct (second_loss k x K X) as [F L].
 destruct (row_loss _ _ _ F L) as (j & J & _).
 pose proof (transfer_root k x s 0 _ _ _ K Head
   (lin3e595_calls.regular_limit k x _ K X (le_n _)) (here _ _ _)) as H.
 rewrite Eq in H.
 rewrite <-(second_input k) in H.
 destruct (depth_cut n (Fb1R (S n)) (callDate x) 0 (secondD k) (initialUpper k) x j G a b t R s c H J Free)
    as (hit & Path & Out).
 destruct (full_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ F J Out) as (dst & Move & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Move)|].
 exists 0,(callDate x),(secondD k),(initialUpper k),x. exists j,G,a,b,t.
 exact (conj F (conj L (conj J End))).
Qed.
End lin3e650_root.

Module lin3e650_last.
Import lin3e221_loop lin3e617_path lin3e41_tow lin3e570_row lin3e619_join lin3e570_chain lin3e565_seed lin3e647_shift lin3e565_tail lin3e550_first
 lin3e636_base lin3e650_root.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e584_plan.amount lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e584_plan.altitude
 lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e584_row.profile lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue
 lin3e554_source.initialUpper lin3e554_guard.upperValue rowIn present overRow.
Lemma clock_snoc ds d r j :
 clockAt (ds++[(d,r)]) j=clockAt ds (thirdDate j).
Proof. induction ds as [|a ds IH];[reflexivity|]. cbn [app clockAt]. rewrite IH. reflexivity. Qed.
Lemma last_caller ds d r P g s C f j w :
 callers (ds++[(d,r)]) P g s C f j w ->
 exists z,callers ds P g s (dP d) (rowIn d r) (thirdDate j) z /\ overRow d r j z w.
Proof.
 induction ds as [|[e a] ds IH] in P,g,s |- *;cbn [app];intro H.
 - inversion H as [|? ? ? ? v ? ? ? ? X E T];subst.
   pose proof (no_caller _ _ _ _ _ _ _ T) as U. subst v.
   exists s. split;[constructor|exact E].
 - inversion H as [|? ? ? ? v ? ? ? ? X E T];subst.
   destruct (IH _ _ _ T) as (z & Z0 & O).
   exists z. split;[eapply oneCaller;[exact X|rewrite clock_snoc in E;exact E|exact Z0]|exact O].
Qed.
Lemma caller_limit n ds d r m f y x :
 let k:=level n in let j:=thirdLength m in
 6<=k -> firstPrice k x -> 9<=m ->
 clockAt ds m<=x -> due (ds++[(d,r)]) j ->
 hasLimit n ds d r m -> (forall i,thirdDate j<=i<m -> rowFund d r i) ->
 hasLimit n (ds++[(d,r)]) f y j.
Proof.
 intros k j K X M L W [V Stop] F.
 pose proof (third_tail m M) as T. fold j in T. split.
 - refine (clock_visits n _ _ _ _ x K X _ W).
   rewrite clock_snoc. exact (Nat.le_trans _ _ _ (earlier_clock _ _ _ (proj1 T)) L).
 - intros R w c (s & B & C & Y) _.
   destruct (last_caller _ _ _ _ _ _ _ _ _ _ C) as (z & H & P & E & _).
   rewrite clock_snoc in B,Y.
   apply (residual n d r _ m (thirdDate j) R z c (proj1 V) Stop T F P ltac:(rewrite E;reflexivity)).
   exists s. exact (conj B (conj H Y)).
Qed.
End lin3e650_last.

Module lin3e653_start.
Import lin3e642_call lin3e643_bridge lin3e639_end lin3e570_block lin3e596_link lin3e566_law lin3e437_six lin3e597_fund lin3e597_cut lin3e565_tail
 lin3e41_fin lin3e554_source lin3e550_first lin3e650_second lin3e650_third lin3e653_find.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude
 lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e39_inst.lamT lin3e39_inst.kapT thirdValue initialUpper
 lin3e554_guard.upperValue lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowIn secondD lin3e570_row.rowPrice lin3e642_pay.visits_left
 thirdLength lin3e570_row.rowFund lin3e647_cut.capped lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow limitAt firstPrice
 lin3e639_end.atDepth.
Definition horizonX k := limitAt (secondD k) (initialUpper k)
  (lin3e639_end.atDepth (frameRows k) (k-7) 11).
Definition horizonY k := limitAt (d4K k 0 0 0) (thirdValue k 0)
  (thirdLength (horizonX k)).
Lemma six_limit x : firstPrice 6 x -> 205<=x<=210.
Proof.
 intro X. split.
 - pose proof (lin3e641_early.early_limit6 6 0 x eq_refl X) as H. exact H.
 - pose proof (proj2 (proj2 (lin3e550_first.second_before_root 6 x ltac:(lia) X))) as T.
   assert (B:lin3e550_first.beyond x<211).
   { apply Nat.nle_gt. intro H.
     pose proof (lin3e546_cut.prior_limit 6 (lin3e549_bounds.callDate 211) (lin3e549_bounds.callDate (lin3e550_first.beyond x)) ltac:(lia) ltac:(unfold lin3e549_bounds.callDate;lia) T) as U.
     refine (lin3e547_bounds.late_date 6 (lin3e549_bounds.callDate 211) ltac:(lia) ltac:(unfold lin3e549_bounds.callDate;lia) _ U).
     pose proof (lin3e639_limit.scale_level 6 ltac:(lia)) as E.
     change (3*lin3e83_law.pK 6=23*4096-11)%Z in E. unfold lin3e549_bounds.callDate,lin3e547_unit.slow. lia. }
   unfold lin3e550_first.beyond in B. lia.
Qed.
Lemma computed_second k :  6<=k -> firstPrice k (horizonX k).
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 assert (U:x<lin3e639_end.atDepth (frameRows k) (k-7) 11).
 { destruct (Nat.eq_dec k 6) as [->|N6];[pose proof (six_limit x X);pose proof (lin3e626_clock.caller_clock (frameRows 6) 11) as Cc;rewrite (frame_len 6) in Cc;change (lin3e639_end.atDepth (frameRows 6) (6-7) 11) with (lin3e617_path.clockAt (frameRows 6) 11);change (4^3) with 64 in Cc;lia|].  pose proof (proj1 (last_funded_age (frameRows k) (k-7) 11 x (frame_len k)
    ltac:(replace (k-7+7) with k by lia;exact X))). lia. }
 assert (E:horizonX k=x).
 { apply limit_eq. split;[lia|]. split.
   - right. exact (proj2 (proj2 (proj2 (proj2 (proj1 (second_loss k x K X)))))).
   - intros i I. exact (proj2 (price_bounds _ _ _ (regular_paid3 k x i ltac:(lia) X I))). }
 rewrite E. exact X.
Qed.
Lemma computed_third k : 6<=k -> thirdLimit k (horizonX k) (horizonY k).
Proof.
 intro K. pose proof (computed_second k K) as X.
 destruct (lin3e597_cut.regular_limit k _ ltac:(lia) X) as (y & Y & _).
 pose proof (proj1 (proj2 Y)) as U.
 assert (E:horizonY k=y).
 { apply limit_eq. split;[exact U|]. split.
   - destruct (Nat.eq_dec y (thirdLength (horizonX k))) as [->|N];[left;reflexivity|].
     right. exact (proj2 (proj2 (proj2 (proj2 (proj1 (third_loss k _ _ K X Y ltac:(lia))))))).
   - intros i I. exact (proj2 (price_bounds _ _ _
       (proj2 (fund_regular k _ y i ltac:(lia) X Y ltac:(lia)) I))). }
 rewrite E. exact Y.
Qed.
End lin3e653_start.

Module lin3e653_site.
Import lin3e549_bounds lin3e617_path lin3e626_clock lin3e41_tow lin3e584_row lin3e584_plan lin3e566_law lin3e437_six lin3e565_tail lin3e41_fin
 lin3e554_source lin3e636_base lin3e653_find lin3e653_start.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices altitude lin3e626_kind.nextKind
 lin3e626_kind.nextSize lin3e640_stop.atTen lin3e39_inst.lamT lin3e39_inst.kapT thirdValue initialUpper lin3e554_guard.upperValue profile amount
 lin3e570_row.rowIn secondD lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e642_pay.visits_left thirdLength lin3e570_row.rowFund
 lin3e647_cut.capped clockState lin3e627_cost.firstLoss lin3e632_row.exactRow limitAt horizonX horizonY.
Definition offset i := if i <? 5 then 0 else 512.
Definition stamp i u := 4^i*(u+4)-offset i-5.
Definition timed i (Q:nat->nat) :=
 forall u,Q u+5+offset i=4^i*(u+4).
Lemma stamp_eq i Q u : timed i Q -> Q u=stamp i u.
Proof. intro H. unfold stamp. specialize (H u). lia. Qed.
Lemma before_shift ds : length ds<=3 -> timed (S (length ds)) (visitDate ds).
Proof.
 intros L u. unfold visitDate,callDate,offset.
 rewrite (proj2 (Nat.ltb_lt (S (length ds)) 5) ltac:(lia)),Nat.pow_succ_r'.
 pose proof (caller_clock ds (S u)) as T.
 replace (S u+3) with (u+4) in T by lia.
 rewrite <-Nat.mul_assoc,<-T.
 assert (1<=clockAt ds (S u)) by
    (pose proof (Nat.pow_nonzero 4 (length ds) ltac:(lia));nia).
 lia.
Qed.
Record site := Site { tier:nat; row:ldat; initial:Z; age:nat }.
Definition update (s:site) i d r m u :=
 if u <? m then Site i d r u else s.
Definition lowerSite k :=
 let x:=horizonX k in let y:=horizonY k in
 update (Site 1 (secondD k) (initialUpper k) x) 2 (d4K k 0 0 0) (thirdValue k 0)
    (thirdLength x) y.
Definition fourthAge k := limitAt (profile k 0) (amount k 0) (thirdLength (horizonY k)).
Definition fourthSite k :=
 update (lowerSite k) 3 (profile k 0) (amount k 0) (thirdLength (horizonY k)) (fourthAge k).
Definition marker s := lostAt (row s) (initial s) (age s).
Definition date s := stamp (tier s) (age s).
End lin3e653_site.

Module lin3e654_focus.
Import lin3e221_loop lin3r_rules lin3e41_tow lin3e570_row lin3e91_chain lin3e569_track lin3e636_ports lin3e38_lvl lin3e647_cut lin3e627_cost
 lin3e39_inst lin3e632_row lin3e38_sz lin3e42_fast lin3e653_find lin3e653_site lin3e636_cut.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude
 lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lamT kapT lin3e566_law.thirdValue lin3e554_source.initialUpper
 lin3e554_guard.upperValue lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD rowPrice lin3e550_first.firstPrice
 lin3e642_pay.visits_left lin3e565_tail.thirdLength rowFund lin3e636_base.clockState stamp limitAt lostAt firstLoss exactRow lin3e653_start.horizonX
 lin3e653_start.horizonY fourthAge.
Local Transparent present.
Definition pinned n (s:site) R dst :=
 let d:=row s in let r:=initial s in let u:=age s in let j:=marker s in
 dP d=PL (level n) (S (tier s)) /\ dlam d=lamT (tier s) /\ RegSz (dP d) /\
 failsPrice d r u /\ landsUntil d r u /\ firstLoss d r u j /\
 exists G a b t,exactRow n (Fb1R (S n)) (date s) (tier s) d r u j G a b t R dst.
Definition returns n s d r m (A:visitState) :=
 forall R w c,A R m w c -> present d r m w ->
 exists dst,c -[tm]->+ dst /\ pinned n s R dst.
Lemma pin_exact n d r i Q u j G a b t R dst :
 6<=level n -> dP d=PL (level n) (S i) -> dlam d=lamT i -> Q=stamp i u ->
 failsPrice d r u -> landsUntil d r u -> firstLoss d r u j ->
 exactRow n (Fb1R (S n)) Q i d r u j G a b t R dst ->
 pinned n (Site i d r u) R dst.
Proof.
 intros K P L E F B J T. unfold pinned,marker,date. cbn [row tier initial age].
 rewrite (lost_eq _ _ _ _ J),<-E. split;[exact P|]. split;[exact L|].
 split;[rewrite P;exact (proj1 (regA_PL (level n) (S i) ltac:(lia)))|].
 split;[exact F|]. split;[exact B|]. split;[exact J|]. exists G,a,b,t. exact T.
Qed.
Lemma pin_change n d r i Q m u s A :
 6<=level n -> dP d=PL (level n) (S (S i)) -> dlam d=lamT (S i) -> timed (S i) Q ->
 capped n i Q d r m A -> returns n s d r m A ->
 u<=m -> (u<m -> failsPrice d r u /\ landsUntil d r u) ->
 returns n (update s (S i) d r m u) d r u A.
Proof.
 intros K P L T V O U H. unfold update.
 destruct (Nat.ltb_spec u m) as [B|B].
 - destruct (H B) as [F Y]. intros R w c S0 [Z0 _].
   destruct (ledger_shape _ _ _ _ _ _ Z0) as (G & a & b & t & W & _). subst w.
   destruct (visit_cutoff n i Q A m d r u G a b t R c (proj1 V) B S0 F Y)
     as (j & (J & dst & Run & End) & _).
   exists dst. split;[exact Run|]. exact (pin_exact _ _ _ _ _ _ _ _ _ _ _ _ _ K P L (stamp_eq _ _ u T) F Y J End).
 - assert (u=m) by lia. subst u. exact O.
Qed.
End lin3e654_focus.

Module lin3e654_keep.
Import lin3e221_loop lin3r_rules lin3e41_tow lin3e570_row lin3e551_read lin3e257_forget lin3e636_ports lin3e38_lvl lin3e565_seed lin3e647_cut
 lin3e627_cost lin3e565_tail lin3e39_inst lin3e650_root lin3e650_last lin3e647_price lin3e653_site lin3e640_quiet lin3e654_focus.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude
 lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lamT kapT lin3e566_law.thirdValue lin3e554_source.initialUpper
 lin3e554_guard.upperValue lin3e584_row.profile lin3e584_plan.amount rowIn lin3e437_six.secondD rowPrice lin3e550_first.firstPrice
 lin3e642_pay.visits_left thirdLength rowFund lin3e636_base.clockState stamp lin3e653_find.limitAt lin3e653_find.lostAt firstLoss
 lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY fourthAge pinned present.
Definition tracked n s i Q d r m A :=
 capped n i Q d r m A /\ returns n s d r m A.
Theorem narrow n s i Q d r m A h u :
 6<=level n -> dP d=PL (level n) (S (S i)) -> dlam d=lamT (S i) -> timed (S i) Q ->
 tracked n s i Q d r m A -> rowRules d r h -> priceStop d r m u ->
 0<u -> (dlo d<=r)%Z ->
 tracked n (update s (S i) d r m u) i Q d r u A.
Proof.
 intros K P L T [V O] (D & Pos & _ & _ & Land) (U & E & B) N Low.
 assert (J:u<m -> failsPrice d r u /\ landsUntil d r u).
 { intro I. assert (F:failsPrice d r u).
   { split;[exact D|]. split;[exact Pos|]. split;[exact N|].
     split;[exact (conj Low (B (u-1) ltac:(lia)))|lia]. }
   exact (conj F (Land _ F)). }
 split;[|exact (pin_change n d r i Q m u s A K P L T V O U J)].
 destruct (Nat.eq_dec u m) as [->|Y];[exact V|].
 destruct (J ltac:(lia)) as [F W]. exact (first_cut _ _ _ _ _ _ _ u (proj1 V) ltac:(lia) F W).
Qed.
Lemma pin_residual n s d r A m j R z c :
 flatVisits (dP d) (rowIn d r) m A -> returns n s d r m A ->
 j<=m<=j+3 -> (forall i,j<=i<m -> rowFund d r i) ->
 present d r j z -> phaseR (visible z)=0 -> A R j z c ->
 exists dst,c -[tm]->+ dst /\ pinned n s R dst.
Proof.
 intros Flat Stop J F P V H. destruct (Nat.eq_dec j m) as [->|N].
 - exact (Stop _ _ _ H P).
 - destruct (quiet_steps d r j (m-j) z (fun i W=>F i ltac:(lia)) P ltac:(lia))
     as (w & Run & End & _).
   destruct (Flat R j z c (m-j) false 0 w ltac:(lia) ltac:(lia) H Run)
     as (mid & Move & Next).
   replace (j+(m-j)) with m in End,Next by lia.
   destruct (Stop _ _ _ Next End) as (dst & Path & Out).
   exists dst. exact (conj (progress_trans _ _ _ _ Move Path) Out).
Qed.
Lemma pin_caller n s ds d r m f y :
 let j:=thirdLength m in
 9<=m -> hasLimit n ds d r m ->
 returns n s d r m (callerState n ds d r) ->
 (forall i,thirdDate j<=i<m -> rowFund d r i) ->
 returns n s f y j (callerState n (ds++[(d,r)]) f y).
Proof.
 intros j M [V _] Stop F R w c (v & B & C & Y) _.
 destruct (last_caller _ _ _ _ _ _ _ _ _ _ C) as (z & H & P & E & _).
 rewrite clock_snoc in B,Y.
 apply (pin_residual n s d r _ m (thirdDate j) R z c (proj1 V) Stop (third_tail m M) F P ltac:(rewrite E;reflexivity)).
 exists v. exact (conj B (conj H Y)).
Qed.
End lin3e654_keep.

Module lin3e654_root.
Import lin3e221_loop lin3e549_bounds lin3e627_arrive lin3e91_chain lin3e569_track lin3e627_scan lin3e627_cost lin3e627_root lin3e437_six
 lin3e554_source lin3e550_first lin3e595_calls lin3e650_root lin3e650_second lin3e632_row lin3e653_site lin3e654_focus.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude
 lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue initialUpper
 lin3e554_guard.upperValue lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowIn secondD lin3e570_row.rowPrice firstPrice
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e570_row.rowFund lin3e636_base.clockState lin3e653_find.limitAt lin3e653_find.lostAt firstLoss
 exactRow lin3e653_start.horizonX lin3e653_start.horizonY fourthAge pinned lin3e570_row.rowList.
Local Transparent lin3e570_row.present.
Lemma pin_root n x :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in
 6<=k -> firstPrice k x -> returns n (Site 1 d r x) d r x (callerState n [] d r).
Proof.
 intros k d r K X.
 intros R w c (s & Head & C & Free) [P _].
 pose proof (no_caller _ _ _ _ _ _ _ C) as Eq.
 destruct (ledger_shape _ _ _ _ _ _ P) as (G & a & b & t & E & _). rewrite E in Eq.
 destruct (second_loss k x K X) as [F L].
 destruct (row_loss _ _ _ F L) as (j & J & _).
 pose proof (transfer_root k x s 0 _ _ _ K Head
   (lin3e595_calls.regular_limit k x _ K X (le_n _)) (here _ _ _)) as H.
 rewrite Eq in H.
 rewrite <-(second_input k) in H.
 destruct (depth_cut n (Fb1R (S n)) (callDate x) 0 (secondD k) (initialUpper k) x j G a b t R s c H J Free)
    as (hit & Path & Out).
 destruct (full_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ F J Out) as (dst & Move & End).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Move)|].
 refine (pin_exact n (secondD k) (initialUpper k) 1 (callDate x) x j G a b t R dst K
    eq_refl eq_refl _ F L J End).
 unfold stamp,offset,callDate. change (4^1) with 4. change (if 1 <? 5 then 0 else 512) with 0. lia.
Qed.
End lin3e654_root.

Module lin3e658_general.
Import Individual62 lin3e267_law lin3e38_lvl lin3e39_inst lin3e41_tow lin3e573_order lin3e584_row lin3e9_unit lin3e581_range lin3e15_cross
 lin3e15_ucls lin3e591_land lin3e27_geo lin3e645_wide lin3e267_class lin3e267_small lin3e270_complete lin3e270_range lin3e40_x lin3e40_w4 lin3e41_fin
 lin3e316_wide lin3e318_three lin3e318_ratio lin3e305_room lin3e656_cost lin3e42_fast lin3e38_sz.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital lamT kapT PL AP WokG lin3e9_inv.mZ.
Definition extendible d r u :=
 next_cost (dcl d) /\ rapid d /\
 forall i,i<=u/2 -> (dlo d<=valueAt d r u i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i)).
Lemma quick_scale i : (16<=lamT (S i))%Z.
Proof.
 rewrite lamT_S. unfold lamNext. rewrite Z.pow_2_r. pose proof (lamT_ge i).
 set (q:=(lamT i*muL (lamT i))%Z).
 assert (T:(10<=q)%Z) by (unfold q,muL;nia). nia.
Qed.
Lemma broad_profile k z :
 6<=k -> z<=k -> next_cost (dcl (profile k z)) /\ rapid (profile k z) /\ wide (profile k z).
Proof.
 intros K Z0. set (i:=rowIndex z). set (P:=PL k (S (S i))).
 assert (R:RegSz P) by exact (proj1 (regA_PL k _ ltac:(lia))).
 split;[destruct z;[exact cf_cost|exact cb_cost]|]. split.
 - exact (conj (quick_scale i) (conj (kap_all k (S i) ltac:(lia)) (toll_ratio P R))).
 - split;[exact R|]. split;[reflexivity|]. split;[exact (proj2 (profile_class z))|].
   change (WokG (AP P) (rowClass z) P (span k i) (residue k (span k i) i)=true).
   destruct (all_width k z K Z0) as [U V]. unfold childH in U,V. fold i in U,V. unfold P.
   rewrite (small_landing k (span k i) i (rowClass z) ltac:(lia) ltac:(lia) ltac:(lia)).
   unfold i. destruct z as [|z].
   + change (WokG (target k 2) ucf3A (PL k 4) (span k 2) 3=true).
     replace (span k 2) with (k+11) by (unfold span;lia). exact (proj1 (windows5 k ltac:(lia))).
   + exact (proj1 (higher_windows k (rowIndex (S z)) ltac:(lia) ltac:(unfold rowIndex;lia))).
Qed.
End lin3e658_general.

Module lin3e658_lower.
Import Individual62 lin3e530_ledger lin3e38_lvl lin3e39_inst lin3e573_order lin3e9_inv lin3e40_x lin3e39_ncfz lin3e40_w4 lin3e41_fin lin3e316_wide
 lin3e318_three lin3e318_ratio lin3e305_room lin3e656_cost lin3e658_general lin3e641_early lin3e641_seed lin3e650_second lin3e650_third lin3e566_law
 lin3e596_marker lin3e597_fund lin3e597_permit lin3e597_order lin3e597_cut lin3e550_first lin3e554_source lin3e565_tail lin3e437_six.
Local Opaque lin3e570_row.rowFund lin3e570_row.rowPrice capital lamT kapT PL lin3e9_unit.AP lin3e15_cross.WokG mZ firstPrice thirdValue initialUpper
 thirdLength.
Lemma age_floor a : a+7<=bound_age a.
Proof. induction a;cbn [bound_age];lia. Qed.
Theorem extend_second k x :
 6<=k -> firstPrice k x -> extendible (secondD k) (initialUpper k) x.
Proof.
 intros K X. split;[exact cz_cost|]. split;[apply middle_rapid;lia|].
 pose proof (proj1 (proj1 (second_loss k x K X))) as D.
 pose proof (early_limit6 k (k-6) x ltac:(lia) X) as A.
 pose proof (age_floor (S (S (k-6)))).
 intros j J B. refine (proj1 (proj2 (wide_properties _ D (wide_middle k _ _ _ ltac:(lia)))) _ _ B).
 unfold valueAt. rewrite scale3_here,offset3_here.
 exact (proj2 (marker_class k x j ltac:(lia) ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))
   ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
Qed.
Theorem extend_third k x y :
 6<=k -> firstPrice k x -> thirdLimit k x y -> y<thirdLength x ->
 extendible (d4K k 0 0 0) (thirdValue k 0) y.
Proof.
 intros K X Y L. split;[exact cb_cost|]. split.
 - exact (conj (quick_scale 1) (conj (kap_all k 2 ltac:(lia))
     (toll_ratio (PL k 3) (regPL k 3 ltac:(lia))))).
 - pose proof (proj1 (proj1 (third_loss k x y K X Y L))) as D.
   assert (W:wide (d4K k 0 0 0)).
   { split;[exact (regPL k 3 ltac:(lia))|]. split;[reflexivity|].
     exact (conj (proj2 (clsX_D ucb3 (or_introl eq_refl))) (wokG4_K k ltac:(lia))). }
   pose proof (proj2 (third_room6 k (k-6) x y ltac:(lia) X Y)) as A.
   pose proof (age_floor (k-6)).
   pose proof (Nat.Div0.mul_div_le (y-9) 4). change (S (bound_age (k-6))<=(y-9)/4) in A.
   intros j J B. refine (proj1 (proj2 (wide_properties _ D W)) _ _ B).
   change ((passAt (lamT 2) (kapT k 2) (thirdValue k 0) y j mod mZ (k+9)=c4h k)%Z).
   pose proof (Nat.Div0.mul_div_le y 2).
   rewrite (at_regular k x y j ltac:(lia) X L),(age_regular k x y j ltac:(lia) X L ltac:(lia)).
   apply fourth_regular;lia.
Qed.
End lin3e658_lower.

Module lin3e668_last.
Import Individual62 lin3e578_idle lin3e223_place lin3e257_forget lin3e257_measured lin3e540_touch lin3e544_head lin3e544_move lin3e546_gate
 lin3e551_path lin3e551_stamp lin3e558_action lin3e558_idle lin3e577_path.
Lemma idle_end k Q q z :
 6<=k -> rootShape k Q z -> (forall i,Q<=i<Q+q -> rootLimit k i) -> Q mod 4+q<=3 -> rootStock k z ->
 exists w, List.tl w=List.tl z /\ rootShape k (Q+q) w /\
   sight k (Q+q) w=atR (lowD k 3) q (sight k Q z) /\
   (forall b e,wideActions (upperP k) (atDate k) Q q b e z b e w) /\ rootStock k w.
Proof.
 intros K. revert Q z. induction q as [|q IH];intros Q z A L M H.
 - exists z. rewrite Nat.add_0_r. split;[reflexivity|]. split;[exact A|].
   split;[reflexivity|]. split;[intros;repeat split|exact H].
 - destruct (idle_head _ _ _ K A (L Q ltac:(lia)) ltac:(lia) H)
     as (v & R & F & E).
   assert (J:S Q mod 4=Q mod 4+1).
   { symmetry. apply (Nat.mod_unique _ _ (Q/4));pose proof (Nat.div_mod Q 4 ltac:(lia));lia. }
   replace (Q+S q) with (S Q+q) in * by lia.
   destruct (IH (S Q) v (root_rise _ _ _ _ _ K eq_refl R A) (fun i B=>L i ltac:(lia)) ltac:(lia) F) as (w & Y & B & P & T & S0).
   exists w. split;[now rewrite Y|]. split;[exact B|]. split.
   + rewrite P,(sight_step _ _ _ _ K (sent_rise _ _ _ _ _ K eq_refl R A)). apply after_move.
   + split;[|exact S0]. intros b e. exists b,e,v. exact (conj (or_introl (onward _ _ b e _ _ R)) (T b e)).
Qed.
End lin3e668_last.

Module lin3e668_law.
Import lin3e549_bounds lin3e595_calls lin3e653_start lin3e548_cut.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e634_pass.marked
 lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill
 lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize
 lin3e640_stop.atTen lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue
 lin3e584_plan.amount lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss
 lin3e632_row.exactRow horizonX horizonY lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e570_row.rowIn lin3e570_row.present lin3e584_row.profile
 lin3e570_row.rowFund lin3e578_head.rootCall lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit
 lin3e437_six.secondD.
Definition finalCall C := (C-12)/4.
Lemma final_bounds k C :
 let x:=horizonX k in let m:=finalCall C in
 6<=k -> lin3e548_cut.firstOver k C ->
 x<=m /\ callDate m<C<=callDate (S m).
Proof.
 intros x m K F. pose proof (computed_second k K) as X.
 assert (B:callDate x<C).
 { destruct (le_lt_dec C (callDate x)) as [H|H];[|exact H].
   exact (False_rect _ (proj2 F (regular_limit k x C K X H))). }
 unfold m,finalCall,callDate in *. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Local Transparent lin3e437_six.secondD.
End lin3e668_law.

Module lin3e669_origin.
Import lin3e549_bounds lin3e570_row lin3e38_lvl lin3e573_order lin3e653_start lin3e664_prefix lin3e548_cut lin3e668_law lin3e323_land lin3e504_hist
 lin3e504_class lin3e504_band lin3e505_pay lin3e502_date lin3e658_lower lin3e641_early lin3e257_measured lin3e318_ratio lin3e318_three lin3e305_room
 lin3e530_ledger lin3e594_prefix lin3e504_update.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX
 horizonY rowPrice lin3e550_first.firstPrice present lin3e584_row.profile rowFund lin3e578_head.rootCall lin3e558_idle.rootStock
 lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate first_date Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add
 N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc
 lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL
 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e270_range.span.
Lemma bottom_cash k u :
 6<=k -> rowIn (lowD k 3) (lin3e504_hist.due k 0) u=lin3e504_hist.due k u.
Proof.
 intro K. induction u as [|u IH];[reflexivity|].
 rewrite due_step by exact K. rewrite <-IH. reflexivity.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e270_range.span.
Lemma bottom_price k u j :
 6<=k -> valueAt (lowD k 3) (lin3e504_hist.due k 0) u j=mark k (S u) j.
Proof.
 intro K. rewrite mark_out by exact K. unfold lin3h15_e505_pay.exitPay. rewrite <-(bottom_cash k u K). reflexivity.
Qed.
Lemma bottom_writes k u m :
 6<=k -> 0<u -> saved (lowD k 3) (lin3e504_hist.due k 0) u m=writes k u m.
Proof.
 intros K U. unfold saved,ledger,lin3h15_e504_class.writes. apply map_ext. intro i.
 change (valueAt (lowD k 3) (lin3e504_hist.due k 0) (u-1) i=mark k u i).
 rewrite bottom_price by exact K. replace (S (u-1)) with u by lia. reflexivity.
Qed.
Lemma bottom_ready k :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> viable d r /\ rapid d.
Proof.
 intros d r K.
 destruct (due_band k 0 ltac:(lia) ltac:(lia)) as [Lo [_ B]].
 pose proof (regPL k 1 ltac:(lia)) as Reg.
 split.
 - exact (conj (proj1 (bottom_ledger k 3 ltac:(lia))) (conj Reg (conj B Lo))).
 - split;[change (16<=68317413376)%Z;lia|].
   exact (conj (kap_all k 0 ltac:(lia)) (toll_ratio _ Reg)).
Qed.
Lemma bottom_age k C :
 6<=k -> lin3e548_cut.firstOver k C -> 2*first_date k+2<=C.
Proof.
 intros K F. destruct (final_bounds k C K F) as [J L].
 pose proof (early_limit6 k (k-6) _ ltac:(lia) (computed_second k K)).
 pose proof (age_floor (S (S (k-6)))).
 pose proof (proj2 (correct_date k k) ltac:(lia)).
 unfold callDate in L. lia.
Qed.
End lin3e669_origin.

Module lin3e669_entry.
Import lin3e525_bridge lin3e91_chain lin3e636_ports.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e584_plan.altitude
 lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper
 lin3e554_guard.upperValue lin3e584_plan.amount lin3e565_tail.thirdLength lin3e570_row.rowPrice lin3e550_first.firstPrice lin3e570_row.present
 lin3e584_row.profile lin3e570_row.rowFund lin3e578_head.rootCall lin3e558_idle.rootStock freeAt lin3h17_e546_gate.rootLimit lin3e540_touch.atDate
 lin3e502_date.first_date lin3h15_e504_hist.due lin3e223_place.upperP.
Definition onRoot n : visitState := fun R u z c=>freeAt n (Fb1R (S n)) R u z c.
Local Transparent lin3e540_touch.atDate lin3e223_place.upperP.
End lin3e669_entry.

Module lin3e670_gap.
Import Individual62 lin3e227_upper lin3e41_tow lin3e570_row lin3e573_order lin3e594_pass lin3e594_prefix lin3e664_solid lin3e9_inv lin3e34_tr
 lin3e530_ledger lin3e9_unit lin3e11_inv lin3e32_lv2 lin3e8_arith lin3e15_cross lin3e558_quiet.
Local Opaque KR.
Lemma empty_stock d G b rs t :
 let P:=dP d in
 LvD d -> stocked P (dM d) (lvOf P (rs,G,None,b)::t) ->
 (4096<=G)%N /\ (KR P+tollL P+4104<=Z.of_N G)%Z.
Proof.
 intros P D H. apply read_stock in H.
 destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K & _).
 change (0<=KR P+tollL P)%Z in K.
 destruct b.
 - change (KR P+tollL P+4104<=Z.of_N G)%Z in H. lia.
 - change (B0of P (dM d)<=Z.of_N G)%Z in H.
   unfold B0of in H. fold (tollL P) in H. lia.
Qed.
Lemma cross_extra d r u m G :
 let P:=dP d in let a:=rowIn d r u in let gs:=passGaps d r u m in
 LvD d -> intact d r u m -> m<=u -> paidSteps d r u (S m) -> (4096<=G)%N ->
 CrossG [dcl d] P a (gs++[G]) /\
 rAt (KR P) a (List.map gz (gs++[G]))=(gz G+4*valueAt d r u m-KR P)%Z /\
 removelast (trR (KR P) a (List.map gz (gs++[G])))=saved d r (S u) (S m).
Proof.
 intros P a gs D I H Pay G0.
 destruct (solid_record d r u m D I H) as [V W]. fold P a gs in V,W.
 destruct (Pay m (le_n _)) as [X Test].
 split.
 - apply partial_scan.
   + apply Forall_app. split;[exact (proj2 (solid_gaps _ _ _ _ D I))|].
     constructor;[exact G0|constructor].
   + rewrite map_app. cbn [List.map]. rewrite lin3e11_inv.trR_snoc,lin3e32_lv2.trR_split,W,V.
     apply Forall_app. split.
     * rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply Pay. lia.
     * constructor;[exact (conj X Test)|constructor].
 - rewrite map_app. cbn [List.map]. rewrite lin3e32_lv2.rAt_snoc,lin3e11_inv.trR_snoc.
   split;[now rewrite V|].
   rewrite lin3e32_lv2.trR_split,W,V. unfold saved,ledger,tagged.
   rewrite seq_S,map_app. replace (S u-1) with u by lia. reflexivity.
Qed.
Local Transparent tollL.
End lin3e670_gap.

Module lin3e671_return.
Import lin3e41_tow lin3e584_row lin3e584_plan lin3e570_row lin3e636_ports lin3e566_law lin3e565_tail lin3e41_fin lin3e39_inst lin3e653_find
 lin3e653_start lin3e653_site lin3e658_general lin3e664_prefix lin3e665_align lin3e666_tail.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e640_stop.lastPrices altitude lin3e626_kind.nextKind
 lin3e626_kind.nextSize lin3e640_stop.atTen lamT kapT thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue amount lin3e437_six.secondD
 lin3e642_pay.visits_left thirdLength lin3e636_base.clockState stamp limitAt lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow horizonX horizonY
 fourthAge rowPrice lin3e550_first.firstPrice rowIn present flexible profile rowFund.
Section ReturnThroughRows.
Variable test : ldat -> Z -> nat -> nat -> nat -> Prop.
Definition lowerTests k :=
 test (d4K k 0 0 0) (thirdValue k 0) 2 (thirdLength (horizonX k)) (horizonY k).
Local Opaque lin3e642_call.frameRows fourthSite.
End ReturnThroughRows.
End lin3e671_return.

Module lin3e676_root.
Import lin3e221_loop lin3e525_depth lin3e41_tow lin3e570_row lin3e91_chain lin3e504_hist lin3e525_plan lin3e257_measured lin3e669_origin
 lin3e525_relay lin3e669_entry lin3e673_free lin3e674_clock.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt
 lin3e570_slots.keptAt lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow
 lin3e653_start.horizonX lin3e653_start.horizonY rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e502_date.first_date
 lin3h15_e504_hist.due lin3e661_place.installed lin3e659_bound.wideMarker lin3e108_end.UKg lin3e9_unit.KR lin3e9_unit.AP lin3e672_lean.afterLean
 lin3e672_lean.behindLean lin3e672_lean.walks lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit.
Theorem root_walk n m :
 let k:=level n in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 6<=k -> lin3e525_relay.roomAt n m ->
 walkingVisits (dP d) (rowIn d r) m (onRoot n).
Proof.
 intros k d r K Room R j t c w T B H Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 exact (free_walk n (Fb1R (S n)) R j t c T w (earlier_room n j m ltac:(lia) Room) H Act).
Qed.
End lin3e676_root.

Module lin3e679_cfz.
Import Individual62 lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e41_tow lin3e316_wide lin3r20_jumpc lin3e12_unit2 lin3e12_inv2
 lin3e15_inst lin3e38_win lin3e257_measured lin3e669_origin.
Local Opaque lin3e108_end.UKg AP lin3b1_jump.LpN.
Lemma same_nf u w :
 NF u -> okS w=okGS w -> okS (u++w)=okGS (u++w).
Proof.
 intros H E. induction H as [|x v F H IH];[exact E|].
 cbn [app okS okGS]. rewrite IH.
 destruct (okGS (v++w)) as [[l s]|];destruct x;try reflexivity;discriminate.
Qed.
Theorem wok2_generic P h c :
 Wok2 P h c=true -> WokG (AP P) ucfz P h c=true.
Proof.
 unfold Wok2,WokG. cbv zeta.
 change (uD ucfz) with 4%Z. change (Z.of_N (ub ucfz)) with 3%Z.
 set (om:=lowW (Z.to_N ((AP P+4-(c-c mod 4)) mod mZ h)) h).
 intro H. apply andb_prop in H as [H T].
 destruct (tail3 om) as [u|] eqn:E;[|discriminate].
 pose proof (tail3_ok _ _ E) as Y.
 assert (L:length om=h) by (unfold om;apply lowW_length).
 assert (F:NF u).
 { assert (A:NF om) by (unfold om;apply NF_lowW).
   rewrite Y in A. apply NF_app in A. exact (proj1 A). }
 assert (A:(h-length (uvi ucfz))=length u).
 { rewrite Y in L. unfold wNF in L. rewrite length_app in L.
   change (length (uvi ucfz)) with 3. cbn [length] in L. lia. }
 rewrite Y,A. unfold wNF. rewrite firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all.
 cbn [firstn skipn app]. rewrite app_nil_r.
 rewrite <- (same_nf u (uvi ucfz) F eq_refl), <- (same_nf u (uvo ucfz) F eq_refl).
 change (u++uvi ucfz) with (wIn u). change (u++uvo ucfz) with (wOut u).
 rewrite T. apply andb_prop in H as [H Z0]. apply andb_prop in H as [H C].
 apply andb_prop in H as [_ J]. rewrite J,C,Z0. reflexivity.
Qed.
Theorem bottom_wide k :
 6<=k -> wide (lowD k 3).
Proof.
 intro K. split;[exact (proj1 (proj2 (proj1 (bottom_ready k K))))|].
 split.
 - change (Z.of_N (9*N.of_nat (dP (lowD k 3))+111)=Z.of_N (9*N.of_nat (dP (lowD k 3))+108+3)). lia.
 - split;[change (0<=4<=1000)%Z;lia|]. exact (wok2_generic _ _ _ (wok2_K k ltac:(lia))).
Qed.
End lin3e679_cfz.

Module lin3e695_line.
Import Individual62 lin3e9_unit lin3e9_inv lin3e41_tow lin3e316_wide lin3e269_low lin3e270_range lin3e267_law lin3e695_drop lin3e39_ncfz lin3e40_x
 lin3e437_six lin3e38_lvl lin3e39_inst lin3e40_w3 lin3e40_w4 lin3e41_fin lin3e581_range lin3e584_row lin3e645_wide lin3e658_general.
Local Opaque lin3e108_end.UKg lin3b1_jump.LpN lin3e678_range.endBand lin3e678_range.startBand lin3e9_inv.kap lin3e15_cross.WokG
 lin3e678_scale.dropScale lin3e675_drop.dropAt mZ PL AP target.
Lemma profiles_lined k z : 6<=k -> z<=k -> linedUp (profile k z).
Proof.
 intros K Z0. split;[exact (proj2 (proj2 (broad_profile k z K Z0)))|].
 split;[change (1<=span k (rowIndex z));unfold span;lia|].
 destruct (all_width k z K Z0) as [U V]. unfold childH in U,V.
 destruct (small_residue k (span k (rowIndex z)) (rowIndex z) ltac:(lia) ltac:(lia) ltac:(lia)) as [q E].
 exists (target k (rowIndex z)),q. exact (conj (in_range k (rowIndex z) ltac:(lia)) E).
Qed.
Lemma from_params d P h c T q :
 wide d -> 1<=h -> dP d=P -> dh d=h -> dc d=c ->
 room P h T -> (AP P-(c-3)=T+q*mZ h)%Z -> linedUp d.
Proof.
 intros W L B H C R E. unfold linedUp. cbv zeta.
 split;[exact W|]. rewrite H,C,B. exact (conj L (ex_intro _ T (ex_intro _ q (conj R E)))).
Qed.
Lemma room_at k h i :
 3<=k -> span k i=h -> room (PL k (S (S i))) h (target k i).
Proof. intros K <-. apply in_range;lia. Qed.
Lemma third_lined k : 6<=k -> linedUp (d4K k 0 0 0).
Proof.
 intro K.
 destruct (small_residue k (k+9) 1 ltac:(lia) (Hj9 k ltac:(lia)) ltac:(pose proof (P3_ka k ltac:(lia));lia)) as [q E].
 refine (from_params _ (PL k 3) (k+9) _ _ _ _ ltac:(lia) _ _ _ (room_at k (k+9) 1 ltac:(lia) ltac:(unfold span;lia)) E).
 - split;[exact (regPL k 3 ltac:(lia))|]. split;[reflexivity|].
   exact (conj (proj2 (clsX_D ucb3 (or_introl eq_refl))) (wokG4_K k ltac:(lia))).
 - reflexivity.
 - reflexivity.
 - exact (c4h_eq k).
Qed.
Lemma second_lined k : 6<=k -> linedUp (secondD k).
Proof.
 intro K. split;[exact (wide_middle k _ _ _ ltac:(lia))|].
 split;[change (1<=k+7);lia|].
 destruct (width_div (k+7) (PL k 2) ltac:(pose proof (P3_ka k ltac:(lia));lia)) as [a A].
 exists (target k 0),(2*a+c3z k/mZ (k+7))%Z. split;[exact (room_at k (k+7) 0 ltac:(lia) ltac:(unfold span;lia))|].
 change (AP (PL k 2)-(c3z k mod mZ (k+7)-3)=target k 0+(2*a+c3z k/mZ (k+7))*mZ (k+7))%Z.
 pose proof (land3_c3z k ltac:(lia)) as G.
 change (AP (PL k 2)-(c3z k-3)=2*mZ (PL k 2)+target k 0)%Z in G.
 rewrite A in G. pose proof (Z.div_mod (c3z k) (mZ (k+7)) ltac:(pose proof (mZ_pos (k+7));lia)).
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc,(Z.mul_comm (_ / _)). lia.
Qed.
End lin3e695_line.

Module lin3e714_digit.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e669_origin
 lin3e665_align lin3e38_win lin3e105_skel lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e547_product.increase lin3e547_product.startMass lin3e547_product.limitMass lin3e309_factors.base_power lin3h17_e546_gate.rootLimit
 lin3e83_law.pK lin3e35_kap.P0K valueAt.
Lemma payment_digit k : (3<=k)%nat -> kap2K k mod 4=3.
Proof.
 intro K.
 pose proof (hres2_K k K) as E. pose proof (c2K_m4 k K) as C.
 apply Z.mod_divide in E;[|change (4^Z.of_nat (S (k+5))<>0);apply Z.pow_nonzero;lia].
 destruct E as [u U].
 change (kap2K k+(lam2-1)*c2K k=u*4^Z.of_nat (S (k+5))) in U.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in U by lia.
 replace (u*(4*4^Z.of_nat (k+5))) with (4*(u*4^Z.of_nat (k+5))) in U by ring.
 unfold lam2 in U. lia.
Qed.
End lin3e714_digit.

Module lin3e716_empty.
Import Individual62 lin3e227_upper lin3e40_cross lin3e41_tow lin3e570_row lin3e573_order lin3e577_tick lin3e594_pass lin3e594_prefix lin3e664_solid
 lin3e9_inv lin3e20_zone lin3e34_tr lin3e445_end lin3e9_unit lin3e11_inv lin3e558_quiet lin3e323_base lin3e670_gap lin3e716_rear lin3e525_tick.
Local Opaque KR.
Definition extraPay d r u m G :=
 let P:=dP d in Z.to_N (gz G+4*valueAt d r u m-KR P-tollL P).
Definition extraRear d r u m G b R :=
 let P:=dP d in
 trailRuns [sixGap P] (runsA P (Some (extraPay d r u m G)) (runsB P b R)).
Theorem extra_kept d r u m G b R :
 let P:=dP d in let row:=lvOf P (saved d r u m,G,None,b) in
 LvD d -> intact d r u m -> m<=u -> paidSteps d r u (S m) ->
 stocked P (dM d) ([row]) -> intact d r (S u) (S m) ->
 exists w, goesUp P (rowIn d r u) ([row]) w /\ kept d r (S u) (S m) R w (extraRear d r u m G b R).
Proof.
 intros P row D I H Pay Stock Next.
 destruct (empty_stock d G b _ _ D Stock) as [L A].
 destruct (cross_extra d r u m G D I H Pay L) as (Run & V & W).
 destruct (Pay m (le_n _)) as [X _].
 destruct D as (Bound & _ & (Ok & Step & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 fold P in A,Pos,V,W,Run. destruct (gap_paid P G _ Pos A X) as [N B].
 exists ((gapsOf P (saved d r (S u) (S m))++[(6*lin3e0_fastphi.LpF P)%N],
    Some (Z.to_N (gz G+4*valueAt d r u m-KR P-tollL P)),b)::[]).
 split.
 - intro Y. pose proof (ascV_placeG _ _ Y _ _ b [] Ok Step ltac:(lia) H0 Run) as Act.
   cbv zeta in Act. rewrite V,W,<-(KR_KU _ H0) in Act. exact (Act N B).
 - split;[exact Next|]. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
End lin3e716_empty.

Module lin3e716_fields.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e323_base lin3e594_prefix lin3e659_bound lin3e664_solid lin3e716_rear lin3e223_place
 lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist lin3e505_clock lin3e554_source lin3e558_quiet lin3e668_law.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Definition secondRear k C T :=
 let d:=secondD k in let r:=initialUpper k in let v:=finalCall C in
 intact d r (S v) (wideMarker d r v) /\
 exists B,T=trailRuns (passGaps d r (S v) (wideMarker d r v)) B.
Definition rootFields k C G a b T :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let rs:=saved d r C m in
 ordinary C (length rs,G,a,b) /\
 stocked (dP d) (dM d) [lvOf (dP d) (rs,G,a,b)] /\ secondRear k C T.
Definition originalRear k G a b T :=
 let P:=upperP k in trailRuns [G] (runsA P a (runsB P b T)).
Lemma root_kept d r C m G a b T :
 intact d r C m ->
 kept d r C m T [lvOf (dP d) (saved d r C m,G,a,b)]
  (trailRuns [G] (runsA (dP d) a (runsB (dP d) b T))).
Proof. intro I. split;[exact I|]. cbn [lvOf runsZ]. rewrite split_trail. reflexivity. Qed.
End lin3e716_fields.

Module lin3e720_land.
Import Individual62 lin3r_rules lin3e41_tow lin3e570_row lin3e672_lean lin3e221_loop lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist
 lin3e544_head lin3e548_cut lin3e554_source lin3e558_idle lin3e668_law lin3e669_entry lin3e91_chain lin3e257_forget lin3e525_depth lin3e548_count
 lin3e549_bounds lin3e549_second lin3e551_gap lin3e551_read lin3e551_path lin3e556_head lin3e583_call lin3e634_expose lin3e650_root lin3e650_second
 lin3e668_last lin3e673_free lin3e674_root.
Local Opaque lin3e573_order.valueAt lin3e227_upper.tollL rootShape rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit.
Definition tailPhase C := C-S (callDate (finalCall C)).
Definition slots k C :=
 let u:=S (finalCall C) in let v:=launch u in
 snd (atR (lowD k 3) (tailPhase C) (due k v,
       (markerAt 2 v,Z.to_N (normalGap k u),None,None))).
Lemma tail_phase C :
 12<=C -> tailPhase C=C mod 4.
Proof.
 intro L. unfold tailPhase,callDate,finalCall.
 pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia.
Qed.
Lemma third_phase k C :
 12<=C -> C mod 4=3 -> slots k C=expected k (S (finalCall C)).
Proof. intros L H. unfold slots. rewrite tail_phase,H by exact L. reflexivity. Qed.
Definition landed n C R w c :=
 let k:=level n in
 exists z,rootShape k C z /\ rootStock k z /\ visible z=slots k C /\
   onRoot n R C z c /\ List.tl z=w.
Theorem last_walk n C R t c w Tail :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in let m:=finalCall C in
 6<=k -> lin3e548_cut.firstOver k C ->
 callerState n [] d r R m t c -> walks (dP d) (rowIn d r m) t R w Tail ->
 exists dst,c -[tm]->+ dst /\ landed n C Tail w dst.
Proof.
 intros k d r m K F (z & T & B & Free) Path.
 pose proof (no_caller _ _ _ _ _ _ _ B) as Eq.
 unfold d,r in Path. rewrite second_input,<-Eq in Path.
 pose proof (proj2 (final_bounds k C K F)) as L. fold m in L.
 pose proof (proj2 (ceiling_count n (C-1) ltac:(lia) (proj1 F (C-1) ltac:(lia)))) as Room.
 destruct (walk_root k m z R Tail w K T (proj1 F _ (proj1 L)) Path) as (v & A & E & Sh & Stock & Rest).
 destruct (free_walk n _ R (callDate m) z c Tail v (earlier_room n (callDate m) (S (C-1)) ltac:(lia) Room) Free A)
   as (mid & Move & Next).
 set (q:=C-S (callDate m)).
 assert (D:S (callDate m)+q=C) by (unfold q;lia).
 assert (J:S (callDate m) mod 4=0).
 { symmetry. apply (Nat.mod_unique _ _ (3+m));unfold callDate;lia. }
 assert (W:launch (S m)=S (callDate m)) by (unfold launch,callDate;lia).
 rewrite W in Sh.
 destruct (idle_end k (S (callDate m)) q v ltac:(lia) Sh
    (fun i I=>proj1 F i ltac:(lia)) ltac:(unfold callDate in *;lia) Stock) as (y & Y & P & G & V & Left).
 destruct (flat_prefix n (Fb1R (S n)) Tail _ q 0 v y mid
   (earlier_room n (S (callDate m)+q) (S (C-1)) ltac:(lia) Room)
   (route_prior _ _ _ _ _ _ _ _ _ _ (V false 0)) Next) as (dst & Run & Out).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Move Run)|].
 rewrite D in P,G,Out. rewrite E in Y.
 exists y. split;[exact P|]. split;[exact Left|]. split;[|exact (conj Out Y)].
 destruct Rest as (b & Vis & _ & Gap).
 unfold sight in G. rewrite <-W,Vis in G. unfold slots. fold k m. rewrite <-Gap,N2Z.id.
 exact (f_equal (@snd Z _) G).
Qed.
End lin3e720_land.

Module lin3e720_second.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e594_prefix lin3e659_bound lin3e716_iter lin3e437_six lin3e554_source lin3e558_quiet
 lin3e668_law lin3e552_start lin3e653_start.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e544_head.rootShape lin3e558_idle.rootStock
 lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit horizonX finalCall rearAfter.
Definition startTwo k B :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 exists G a b T,2*(x/2)+spare a=x /\
 stocked (dP d) (dM d) [lvOf (dP d) (saved d r x (x/2),G,a,b)] /\
 B=trailRuns [G] (runsA (dP d) a (runsB (dP d) b T)).
Definition secondTail k C B :=
 let m:=finalCall C in let x:=horizonX k in let d:=secondD k in let r:=initialUpper k in
 trailRuns (passGaps d r (S m) (wideMarker d r m))
  (rearAfter d r x (x/2) (S (m-x)) B).
Local Transparent rearAfter.
End lin3e720_second.

Module lin3e720_law.
Import Individual62 lin3e525_tick lin3e223_place lin3e668_law lin3e549_second lin3e557_fields lin3e716_fields lin3e720_second lin3e288_reserve
 lin3e505_pay lin3e507_seq.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e525_bridge.freeAt
 lin3h17_e546_gate.rootLimit lin3e653_start.horizonX finalCall lin3e716_iter.rearAfter secondTail.
Definition placed k u := fee k (rootAge u).
Definition merged k u :=
 let d:=rootAge u in save (upperP k) (Z.to_N (normalGap k u))
    (exitPay k (2*d) d) (exitPay k (2*d+1) (S d)).
Local Opaque lin3h16_e507_seq.fee save normalGap lin3h15_e505_pay.exitPay sixGap.
End lin3e720_law.

Module lin3e729_caller.
Import lin3r_rules lin3e41_tow lin3e570_row lin3e551_read lin3e636_ports lin3e565_seed lin3e565_tail lin3e650_root lin3e257_forget lin3e566_stream
 lin3e650_last lin3e729_quiet.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt
 lin3e578_head.rootCall lin3e634_pass.marked lin3e230_cost.thirdGap lin3e288_reserve.save lin3e630_seed.fourFund lin3e631_shape.widthBudget
 lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt lin3e584_plan.altitude lin3e626_kind.nextKind
 lin3e626_kind.nextSize lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue
 lin3e584_plan.amount lin3e437_six.secondD thirdLength lin3e636_base.clockState lin3e627_cost.firstLoss lin3e632_row.exactRow rowPrice rowFund
 lin3e550_first.firstPrice rowIn lin3e584_row.profile present.
Definition returnFields d r m :=
 let j:=thirdLength m in let h:=thirdDate j in
 advanceFields d r h (m-h) (h/2,rowGap d r j,None,None).
Definition returnedRow d r m z w :=
 present d r m z /\ visible z=returnFields d r m /\ tl z=w.
Lemma last_quiet A d r m j R z c :
 flatVisits (dP d) (rowIn d r) m A -> j<=m<=j+3 ->
 (forall i,j<=i<m -> rowFund d r i) ->
 present d r j z -> phaseR (visible z)=0 -> A R j z c ->
 exists dst w,c -[tm]->* dst /\ A R m w dst /\ present d r m w /\
 visible w=advanceFields d r j (m-j) (visible z) /\ tl w=tl z.
Proof.
 intros Flat J F P V H. destruct (Nat.eq_dec j m) as [->|N].
 - exists c,z. rewrite Nat.sub_diag. split;[apply evstep_refl|]. auto.
 - destruct (quiet_exact d r j (m-j) z (fun i W=>F i ltac:(lia)) P ltac:(lia))
     as (w & Run & End & G & E).
   destruct (Flat R j z c (m-j) false 0 w ltac:(lia) ltac:(lia) H Run)
     as (mid & Move & Next).
   replace (j+(m-j)) with m in End,Next by lia.
   exists mid,w. exact (conj (progress_evstep _ _ _ Move) (conj Next (conj End (conj E G)))).
Qed.
Theorem return_caller n ds d r m f y R w c :
 let j:=thirdLength m in
 9<=m -> hasLimit n ds d r m ->
 (forall i,thirdDate j<=i<m -> rowFund d r i) ->
 callerState n (ds++[(d,r)]) f y R j w c ->
 exists dst z,c -[tm]->* dst /\ callerState n ds d r R m z dst /\ returnedRow d r m z w.
Proof.
 intros j M [V _] F (v & B & C & Y).
 destruct (last_caller _ _ _ _ _ _ _ _ _ _ C) as (z & H & P & E & T).
 rewrite clock_snoc in B,Y.
 assert (Q:callerState n ds d r R (thirdDate j) z c) by (exists v;exact (conj B (conj H Y))).
 destruct (last_quiet _ _ _ _ _ _ _ _ (proj1 V) (third_tail m M) F P
    ltac:(rewrite E;reflexivity) Q) as (dst & t & Path & End & S0 & Vis & Tail).
 rewrite E in Vis. exists dst,t. exact (conj Path (conj End (conj S0 (conj Vis (eq_trans Tail T))))).
Qed.
End lin3e729_caller.

Module lin3e729_slots.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e323_base lin3e716_rear lin3e437_six lin3e554_source lin3e558_quiet lin3e551_read
 lin3e569_track lin3e653_start lin3e675_close lin3e257_budget lin3e729_caller lin3e720_second.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e544_head.rootShape
 lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit horizonX lin3e668_law.finalCall lin3e716_iter.rearAfter returnFields.
Definition slotRuns P (v:fields) T :=
 let '(_,G,a,b):=v in trailRuns [G] (runsA P a (runsB P b T)).
Definition oldSlots d r u T := slotRuns (dP d) (returnFields d r u) T.
Theorem keep_slots d r u R z w :
 returnedRow d r u z w ->
 kept d r u (u/2) R z (oldSlots d r u (runsZ (Pnx (dP d)) w R)).
Proof.
 intros (P & V & T).
 pose proof (proj1 (whole_prefix _ _ _ _ R P)) as I.
 destruct (ledger_shape _ _ _ _ _ _ (proj1 P)) as (G & a & b & t & Eq & F).
 subst z. cbn [tl] in T. subst w. rewrite visible_row in V.
 split;[exact I|]. unfold oldSlots. rewrite <-V. cbn [slotRuns runsZ lvOf]. rewrite split_trail. reflexivity.
Qed.
Lemma slot_start k R z w :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 returnedRow d r x z w ->
 startTwo k (oldSlots d r x (runsZ (Pnx (dP d)) w R)).
Proof.
 intros d r x ((P & S0) & V & T).
 destruct (ledger_shape _ _ _ _ _ _ P) as (G & a & b & t & Eq & F).
 subst z. cbn [tl] in T. subst w. rewrite visible_row in V.
 exists G,a,b,(runsZ (Pnx (dP d)) t R). split;[exact F|]. split.
 - apply lin3e558_quiet.read_stock. apply lin3e558_quiet.read_stock in S0. exact S0.
 - unfold oldSlots. rewrite <-V. reflexivity.
Qed.
End lin3e729_slots.

Module lin3e764_clock.
Import lin3e626_clock lin3e584_row lin3e584_plan lin3e635_stream lin3e636_ports lin3e636_base lin3e565_tail lin3e653_find lin3e653_site.
Definition lag z i := if i <? 5+z then 0 else 512*4^z.
Definition stampZ z i u := 4^i*(u+4)-lag z i-5.
Definition timedZ z i (Q:nat->nat) :=
 forall u,Q u+5+lag z i=4^i*(u+4).
Definition dateZ z s := stampZ z (tier s) (age s).
Lemma time_eq z i Q u : timedZ z i Q -> Q u=stampZ z i u.
Proof. intro H. unfold stampZ. specialize (H u). lia. Qed.
Lemma time_raw z ds : length ds<=3+z -> timedZ z (S (length ds)) (visitDate ds).
Proof.
 intros L u. unfold lag. rewrite (proj2 (Nat.ltb_lt (S (length ds)) (5+z)) ltac:(lia)).
 pose proof (proj2 (family_clock ds u)) as E. unfold afterDate in E. unfold visitDate. lia.
Qed.
Fixpoint ordinary k z :=
 match z with
 | 0=>(thirdLength (fourthAge k),fourthSite k)
 | S j=>let '(m,s):=ordinary k j in let d:=profile k (S j) in
        let r:=amount k (S j) in let u:=limitAt d r m in
        (thirdLength u,update s (4+j) d r m u)
 end.
End lin3e764_clock.

Module lin3e765_back.
Import lin3e764_clock.
Local Opaque lin3e584_row.profile lin3e584_plan.amount.
Definition indexAge k i := fst (ordinary k i).
End lin3e765_back.

Module lin3e766_growth.
Import lin3e41_tow lin3e318_three lin3e573_order lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_head lin3e675_zero lin3e695_turn
 lin3e665_align lin3e39_inst lin3e227_upper lin3e663_rate lin3e716_iter.
Local Opaque tollL lin3e9_unit.KR valueAt lin3e594_prefix.passGaps lin3e570_row.rowIn lin3e9_unit.AP.
Lemma fifty i : (50<=lamT i)%Z.
Proof.
 transitivity (4^3)%Z;[lia|].
 refine (Z.le_trans _ _ _ _ (retreat_bound i)). apply Z.pow_le_mono_r;[lia|].
 destruct i;unfold retreat;[lia|]. pose proof (Nat.pow_nonzero 4 i ltac:(lia)). lia.
Qed.
Lemma next_full d r i u :
 viable d r -> dlam d=lamT i -> rapid d ->
 (dM d<valueAt d r u (u/2))%Z ->
 fitsRow d r (S u) (u/2) /\ forced d r (S u) /\ wideMarker d r (S u)<=u/2.
Proof.
 intros V L A Excess. pose proof (fifty i) as G.
 destruct A as (_ & K & M & _ & B & Cost).
 assert (T:(tollL (dP d)<=valueAt d r (S u) (u/2))%Z).
 { rewrite aged_mark by (exact (proj1 V) || (pose proof (Nat.Div0.mul_div_le u 2);lia)). nia. }
 destruct (reached_bar d r (S u) (u/2) (Nat.Div0.div_le_mono u (S u) 2 ltac:(lia)) ltac:(lia))
   as [F H]. split;[|exact (conj F H)].
 destruct (Nat.eq_dec (wideMarker d r (S u)) (u/2)) as [E|N].
 - right. split;[exact H|]. unfold pays. rewrite E. exact T.
 - left. lia.
Qed.
Lemma restart_visits d r i u :
 viable d r -> dlam d=lamT i -> rapid d -> durable d r u -> markedFrom d r u ->
 (dM d<valueAt d r u (u/2))%Z ->
 forall t,canKeep d r (S u+t) (savedCount d r (S u) (u/2) t).
Proof.
 intros V L A Long Mark X t.
 destruct (next_full d r i u V L A X) as (Fit & F & Small).
 assert (Y:forall a,forced d r (S u+a) /\ wideMarker d r (S u+a)<=u/2).
 { intro a. destruct (drift _ _ _ _ a (proj1 V) (proj1 (proj2 (proj2 V))) L F) as [B C].
   split;[exact B|lia]. }
 destruct (Y t) as [G H].
 assert (N:savedCount d r (S u) (u/2) t<=S u+t /\ fitsRow d r (S u+t) (savedCount d r (S u) (u/2) t)).
 { destruct t as [|t];cbn [savedCount].
   - rewrite Nat.add_0_r. split;[pose proof (Nat.Div0.mul_div_le u 2);lia|exact Fit].
   - rewrite Nat.add_succ_r. split;[|exact (next_fits _ _ _ _ V L A (proj1 (Y t)))].
     pose proof (proj2 (Y t)). pose proof (Nat.Div0.mul_div_le u 2). lia. }
 split;[exact (proj1 N)|]. split;[exact (proj2 N)|]. split;[exact G|].
 split;[exact (Mark (S u+t) _ ltac:(lia) H)|].
 intros j J. exact (Long (S u+t) j ltac:(lia) ltac:(lia) (proj2 (proj2 (lin3e664_prefix.usable d r (S u+t) V)) _ J)).
Qed.
End lin3e766_growth.

Module lin3e767_fund.
Import lin3e41_tow lin3e550_first lin3e570_row lin3e525_tick lin3e288_reserve lin3e565_seed lin3e597_cut lin3e565_tail lin3e572_real lin3e573_guard
 lin3e572_depth lin3e729_caller lin3e566_stream lin3e577_block lin3e597_link.
Local Opaque lin3e584_row.profile lin3e584_plan.amount.
Definition slotFee d r y :=
 let h:=thirdLength y in let v:=thirdDate h in
 hold (dP d) (rowGap d r h) (rowPrice d r v).
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
Lemma phase_one d r y :
 y=S (thirdDate (thirdLength y)) ->
 returnFields d r y=(S (thirdDate (thirdLength y)/2),sixGap (dP d),Some (slotFee d r y),None).
Proof.
 intro H. unfold returnFields. cbv zeta.
 replace (y-thirdDate (thirdLength y)) with 1 by lia. reflexivity.
Qed.
Lemma phase_rich k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 6<=k -> firstPrice k x -> thirdLimit k x y ->
 rich (dP d) (rowGap d r (thirdLength y)).
Proof.
 intros d r K X Y.
 destruct (regular_third_link k x y (nextHeight k+3) K X Y (le_n _))
   as (_ & _ & _ & Size & _ & _ & _ & _ & Pay & _).
 exact (wide_rich _ _ _ Size (Pay _ (le_n _))).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
End lin3e767_fund.

Module lin3i36_visit.
Import Individual62 lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e577_tick lin3e570_row lin3e570_chain
 lin3e582_flow lin3e583_pass lin3e583_block lin3e583_chain lin3e636_ports lin3e664_prefix lin3e665_align lin3e666_tail lin3e672_lean lin3e674_clock
 lin3e674_lift lin3e675_zero.
Definition overV (A:visitState) d r : visitState :=
 fun R h t c => exists z, overRow d r h z t /\ A R (thirdDate h) z c.
Definition visitsV P (g:nat->Z) m (A:visitState) :=
 flexible P A /\ flatVisits P g m A /\ walkingVisits P g m A.
Lemma third_add h q : thirdDate (h+q)=thirdDate h+4*q.
Proof. unfold thirdDate. lia. Qed.
Theorem flexible_over A d r : flexible (dP d) A -> flexible (Pnx (dP d)) (overV A d r).
Proof.
 intros F R j z c T w (v & B & H) E. unfold overRow in B.
 destruct (slots_tail _ _ _ _ _ _ _ _ _ B E) as (y & L & Eq).
 exists y. exact (conj L (F _ _ _ _ _ _ H Eq)).
Qed.
Theorem flat_over A d r m M : RegA (dP d) -> thirdDate M<=m -> (forall l,l<=M -> routePaid d r l) ->
 flatVisits (dP d) (rowIn d r) m A -> flatVisits (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM Pay Flat R j t c q a p w Hj Hq (z & O & Start) Act.
 destruct (route_chain d r j q z t a p a p w Rg (fun i H=>Pay i ltac:(lia)) O Act) as (y & Low & O').
 pose proof (third_add j q) as E1. pose proof (third_add (j+q) (M-(j+q))) as E2.
 replace (j+q+(M-(j+q))) with M in E2 by lia.
 destruct (Flat R (thirdDate j) z c (4*q) a p y ltac:(lia) ltac:(lia) Start Low) as (dst & Run & End).
 exists dst. split;[exact Run|]. exists y. split;[exact O'|]. rewrite E1. exact End.
Qed.
Theorem walking_over A d r m M : RegA (dP d) -> thirdDate M<=m -> (forall l,l<=M -> routePaid d r l) ->
 flatVisits (dP d) (rowIn d r) m A -> walkingVisits (dP d) (rowIn d r) m A ->
 walkingVisits (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM Pay Flat Walk R j t c v Tail Hj (z & O & Start) Run.
 destruct (walking_parent d r j z R Tail t v Rg (fun l H=>Pay l ltac:(lia)) O Run) as (s & w & Path & Step & O').
 pose proof (third_add (S j) (M-S j)) as E2. replace (S j+(M-S j)) with M in E2 by lia.
 assert (E1:thirdDate (S j)=S (thirdDate j+3)) by (unfold thirdDate;lia).
 destruct (Flat R (thirdDate j) z c 3 false 0 s ltac:(lia) ltac:(lia) Start Path) as (mid & Move & Next).
 destruct (Walk R (thirdDate j+3) s mid w Tail ltac:(lia) Next Step) as (dst & Back & Done).
 exists dst. split;[exact (progress_trans _ _ _ _ Move Back)|].
 exists w. split;[exact O'|]. rewrite E1. exact Done.
Qed.
Lemma route_still P r a p z b e w : routeAt P r a p z b e w -> e=p -> goesUp P r z w /\ a=b.
Proof.
 intros H E. destruct H.
 - split;[assumption|reflexivity].
 - exfalso. pose proof (lin3e540_visit.short_grows j p). unfold e in E. lia.
 - exfalso. unfold lin3e521_scale.dbHeight,lin3e371_end.endHeight in E. lia.
Qed.
Lemma actions_order P f q : forall u a p z b e w, routeActions P f u q a p z b e w -> p<=e.
Proof.
 induction q as [|q IH];intros u a p z b e w H.
 - destruct H as (_ & -> & _). apply le_n.
 - destruct H as (h & i & v & A & Y). pose proof (route_order _ _ _ _ _ _ _ _ A). pose proof (IH _ _ _ _ _ _ _ Y). lia.
Qed.
Theorem flat_of_walking P g m A : walkingVisits P g m A -> flatVisits P g m A.
Proof.
 intros Walk R j t c q. revert R j t c.
 induction q as [|q IH];intros R j t c a p w Hj Hq Start Act;[lia|].
 destruct Act as (h & i & v & A1 & Y).
 pose proof (route_order _ _ _ _ _ _ _ _ A1) as O1. pose proof (actions_order _ _ _ _ _ _ _ _ _ _ Y) as O2.
 assert (i=p) by lia. subst i.
 destruct (route_still _ _ _ _ _ _ _ _ A1 eq_refl) as (Up & <-).
 assert (W:walks P (g j) t R v R).
 { intros X G. exact (lin3e103_asc.ascV_W _ _ _ _ _ _ (Up X) G R). }
 destruct (Walk R j t c v R ltac:(lia) Start W) as (mid & Run & Next).
 destruct q as [|q].
 - destruct Y as (_ & _ & <-). exists mid. replace (j+1) with (S j) by lia. exact (conj Run Next).
 - destruct (IH R (S j) v mid a p w ltac:(lia) ltac:(lia) Next Y) as (dst & Run2 & End).
   exists dst. replace (j+S (S q)) with (S j+S q) by lia. exact (conj (progress_trans _ _ _ _ Run Run2) End).
Qed.
Theorem walking_visits P g m A : flexible P A -> walkingVisits P g m A -> visitsV P g m A.
Proof. intros F W. exact (conj F (conj (flat_of_walking P g m A W) W)). Qed.
Lemma visits_ext P g g' m A : (forall u,u<m -> g u=g' u) -> visitsV P g m A -> visitsV P g' m A.
Proof.
 intros E (F & _ & Walk). apply walking_visits;[exact F|].
 intros R j t c v Tail Hj Start Run. rewrite <-(E j ltac:(lia)) in Run. exact (Walk R j t c v Tail Hj Start Run).
Qed.
Definition fromV (A:visitState) (u0:nat) : visitState := fun R u z c => u0<=u /\ A R u z c.
Lemma visits_from P g g' m A u0 : (forall u,u0<=u<m -> g u=g' u) -> visitsV P g m A -> visitsV P g' m (fromV A u0).
Proof.
 intros E (F & _ & Walk). apply walking_visits.
 - intros R j z c T w [L H] Eq. exact (conj L (F _ _ _ _ _ _ H Eq)).
 - intros R j t c v Tail Hj [L Start] Run. rewrite <-(E j ltac:(lia)) in Run.
   destruct (Walk R j t c v Tail Hj Start Run) as (dst & Mv & End). exists dst. split;[exact Mv|]. split;[lia|exact End].
Qed.
Lemma visits_less P g m m' A : m'<=m -> visitsV P g m A -> visitsV P g m' A.
Proof.
 intros L (F & Flat & Walk). split;[exact F|]. split.
 - intros R j t c q a p w Hj Hq. exact (Flat R j t c q a p w ltac:(lia) Hq).
 - intros R j t c v Tail Hj. exact (Walk R j t c v Tail ltac:(lia)).
Qed.
Theorem over_visits A d r m M : RegA (dP d) -> thirdDate M<=m -> (forall l,l<=M -> routePaid d r l) ->
 visitsV (dP d) (rowIn d r) m A -> visitsV (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM Pay (F & Flat & Walk).
 split;[exact (flexible_over A d r F)|].
 split;[exact (flat_over A d r m M Rg HM Pay Flat)|exact (walking_over A d r m M Rg HM Pay Flat Walk)].
Qed.
Fixpoint stackV (A:visitState) (l:list (ldat*Z)) : visitState :=
 match l with [] => A | (d,r)::l' => stackV (overV A d r) l' end.
Inductive towerV : list (ldat*Z) -> nat -> (nat->Z) -> nat -> nat -> (nat->Z) -> nat -> Prop :=
| tv_nil P g m M : M<=m -> towerV [] P g m P g M
| tv_cons d r l P g m M1 P' g' M :
   P=dP d -> (forall u,u<m -> g u=rowIn d r u) -> RegA (dP d) -> thirdDate M1<=m ->
   (forall i,i<=M1 -> routePaid d r i) ->
   towerV l (Pnx (dP d)) (childClock d r) M1 P' g' M ->
   towerV ((d,r)::l) P g m P' g' M.
Theorem tower_visits l : forall A P g m P' g' M,
 towerV l P g m P' g' M -> visitsV P g m A -> visitsV P' g' M (stackV A l).
Proof.
 induction l as [|[d r] l IH];intros A P g m P' g' M T V.
 - inversion T as [P0 g0 m0 M0 HM|];subst. cbn [stackV]. exact (visits_less _ _ _ _ _ HM V).
 - inversion T as [|d0 r0 l0 P0 g0 m0 M1 P1 g1 M0 EP Eg Rg HM Pay T'];subst. cbn [stackV].
   apply (IH _ _ _ _ _ _ _ T').
   exact (over_visits A d r m M1 Rg HM Pay (visits_ext _ _ _ _ _ Eg V)).
Qed.
End lin3i36_visit.

Module lin3i09_fee.
Import Individual62 lin3e729_caller lin3e729_quiet lin3e565_seed lin3e565_tail lin3e566_stream.
Local Opaque lin3e573_order.valueAt lin3e27_geo.lam2.
Lemma third_len j a : a<4 -> thirdLength (thirdDate j+a)=j.
Proof.
 intro A. unfold thirdLength,thirdDate. replace (9+4*j+a-9) with (a+j*4) by lia.
 rewrite Nat.div_add by lia. rewrite (Nat.div_small a 4 A). reflexivity.
Qed.
Local Transparent returnFields.
Lemma fields_at d r j a : a<4 ->
 returnFields d r (thirdDate j+a)=advanceFields d r (thirdDate j) a (thirdDate j/2,rowGap d r j,None,None).
Proof.
 intro A. unfold returnFields. cbv zeta. rewrite (third_len j a A).
 replace (thirdDate j+a-thirdDate j) with a by lia. reflexivity.
Qed.
Theorem fields_none d r j : returnFields d r (thirdDate j)=(thirdDate j/2,rowGap d r j,None,None).
Proof.
 pose proof (fields_at d r j 0 ltac:(lia)) as H. rewrite Nat.add_0_r in H. exact H.
Qed.
End lin3i09_fee.

Module lin3i43_root.
Import Znumtheory Zpow_facts lin3e9_unit lin3e41_tow.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Opaque lin3e227_relay.balanceAt.
Lemma pos_wide (d:ldat) (r:Z) u : 2<=u -> (valueAt d r u 0<=APz (dP d))%Z -> 0<wideMarker d r u.
Proof.
 intros U F. unfold lin3e659_bound.wideMarker.
 pose proof (lin3e653_find.boundary_spec (fun i=>(valueAt d r u i<=?APz (dP d))%Z) (u/2)) as H.
 cbv beta zeta in H. destruct H as (_ & E & _). revert E.
 generalize (lin3e653_find.boundary_at (fun i=>(valueAt d r u i<=?APz (dP d))%Z) (u/2)).
 intros b E. destruct b as [|b];[|clear;lia].
 exfalso. destruct E as [E|E].
 - assert (1<=u/2) by (apply Nat.div_le_lower_bound;clear - U;lia). clear - E H. lia.
 - apply Z.leb_gt in E. clear - E F. lia.
Qed.
Lemma saved_last (d:ldat) (r:Z) u m t : savedCount d r u m (S t)=wideMarker d r (u+t).
Proof. reflexivity. Qed.
End lin3i43_root.

Module lin3i49_final.
Import lin3e437_six lin3e554_source lin3e572_real lin3e597_fund lin3e653_start lin3e566_law.
Local Opaque lin3e27_geo.lam2 initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ horizonX horizonY lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e653_find.limitAt.
Lemma third_base k : 6<=k -> lin3e572_depth.base (lin3e572_real.thirdData k 0)=thirdValue k 0.
Proof.
 intro K. change (lin3e572_step.nextBase (secondD k) (initialUpper k)=thirdValue k 0).
 exact (lin3e597_fund.start_regular k (horizonX k) ltac:(lia) (lin3e653_start.computed_second k K)).
Qed.
End lin3i49_final.
