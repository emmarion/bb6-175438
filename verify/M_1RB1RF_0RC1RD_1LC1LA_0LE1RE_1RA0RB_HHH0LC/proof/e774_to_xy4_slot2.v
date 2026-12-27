(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c2_to_c9_glue d0_to_e12_ret d31_to_e16_pi e103_to_xv8_ftr e110_to_h08_path e17_to_f74_low e184_to_e227_upper
 e185_to_e650_third e221_to_e613_wide e224_to_e483_uniform e229_to_e302_slope e229_to_e549_four e232_to_e493_land e235_to_e538_residue
 e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e26_to_e485_digits e27_to_e28_merge e27_to_e38_up
 e27_to_xv8_fall e305_to_e311_small e30_to_e40_chk e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow
 e424_to_e581_prices e437_to_e566_core e445_to_i49_final e491_to_e706_join e499_to_e512_hit e512_to_e595_gate e516_to_e715_compare e522_to_e566_weight
 e534_to_e575_words e534_to_e596_child e547_to_h17_limit e549_to_i12_two e554_to_e698_cut e557_to_e557_band e565_to_exv_law e569_to_e597_land
 e577_block_to_depth e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e732_to_v12_mid e774_to_xf2_cut
 e786_to_v10_fold e83_to_e89_tokj m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e774_resume.
Import List lin3e41_tow lin3e323_base lin3e525_tick lin3e570_row lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e666_tail lin3e672_lean
 lin3e674_clock lin3e716_rear lin3r_rules lin3e20_zone lin3e227_upper lin3e230_cost lin3e551_read lin3e695_edge lin3e729_row lin3e716_iter
 lin3e732_parent lin3e558_quiet lin3e766_growth lin3e768_pass lin3e769_ready lin3e774_inside lin3e771_resume lin3e774_pass.
Local Opaque tollL lin3e9_unit.KR lin3e573_order.valueAt passGaps rowIn lin3e9_unit.AP rowPrice backGap further.
Theorem train_pair A d r i u m z R c j g gf U :
 let P:=dP d in let T:=runsZ (Pnx P) (tl z) R in let x:=rowPrice d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> readyRow d r i u m -> (dM d<x<tollL P)%Z ->
 trainPrice d x -> slotReady P x g -> (0<=thirdGap P gf)%Z ->
 tl z=[] -> walks (Pnx P) (further P x g gf) [] R [] U ->
 A R u z c -> present d r u z -> visible z=(j,sixGap P,Some g,Some gf) ->
 exists dst,c -[tm]->* dst /\ A (afterExtra d r u m g U) m [] dst.
Proof.
 intros P T x Flex Walk Lt Ready Price Band Check Room Empty Child Start Pres View.
 destruct (Ready Lt) as (V & L & Rap & Long & Line & Dig).
 pose proof (proj2 Pres) as Stock. unfold stocked in Stock. rewrite View in Stock.
 assert (W:(4100<=g)%N) by exact (proj2 Stock).
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View in Old. fold P T in Old.
 assert (EqT:T=R) by (unfold T;now rewrite Empty).
 rewrite <-EqT in Child.
 pose proof (train_parent d r u z g gf T [] U V Long Dig Pres Band W Check Room Child) as Act.
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[sixGap P],Some g,Some gf)] T).
 { unfold P at 1. rewrite (proj2 Old). cbn [runsZ]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ Lt (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig (proj1 Price)) as Later.
 set (w:=backGap P x g).
 assert (Keep:kept d r (S u) (u/2) U
   ((passGaps d r (S u) (u/2)++[w],None,None)::[]) (runsZ P (([w],None,None)::[]) U)).
 { split.
   - destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
     destruct (lt_dec (wideMarker d r u) (u/2)) as [J|J].
     + pose proof (proj1 (first_iff d r u V Rap) (or_introl J)) as B.
       change (tollL P<=x)%Z in B. lia.
     + replace (u/2) with (wideMarker d r u) by lia. exact Good.
   - cbn [runsZ]. rewrite split_trail. reflexivity. }
 destruct (run_kept A d r (S u) (u/2) U _ mid _ m (m-S u)
    Flex Walk V Rap Line Later Next Keep ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
End lin3e774_resume.

Module lin3x93_route.
Import lin3e38_sz lin3e41_tow lin3e223_place lin3e257_measured lin3e504_update lin3e505_pay lin3e548_cut lin3e504_hist lin3e259_index lin3e549_bounds
 lin3e595_gate lin3e557_band lin3e557_fields lin3e507_seq lin3e229_hit lin3e255_tick lin3e516_origin lin3e507_bill lin3e271_full lin3e546_order
 lin3e42_fast lin3e38_fin lin3e288_class.
Local Opaque lin3e573_order.valueAt.
Theorem hit_band23 P b c x : RegSz P ->
 (0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P -> b<=x ->
 1024*4^Z.of_nat P*x+256*4^Z.of_nat P+8<=5888*(4^Z.of_nat P*4^Z.of_nat P) ->
 4*Z.of_nat (2*S P+2)+8<=hitY P b c x /\ 8*hitY P b c x+8<=23*4^Z.of_nat (2*S P+2))%Z.
Proof.
 intros Reg B0 B1 C0 C1 O X. pose proof (A_big _ Reg). pose proof (n_A _ Reg).
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4)%Z by lia.
 rewrite !Z.pow_add_r by lia. change (4^4)%Z with 256%Z. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (2*Z.of_nat P+4)%Z by lia.
 set (A:=(4^Z.of_nat P)%Z) in *.
 assert (0<=A*(x-b))%Z by (apply Z.mul_nonneg_nonneg;lia).
 assert (0<=A*b)%Z by (apply Z.mul_nonneg_nonneg;lia).
 replace (A*(32+128*(x-b)))%Z with (32*A+128*(A*(x-b)))%Z by ring.
 assert (A*(x-b)=A*x-A*b)%Z by ring.
 replace (1024*A*x)%Z with (1024*(A*x))%Z in X by ring.
 split;lia.
Qed.
Theorem hit_bandE P b c x : RegSz P ->
 (0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P -> b<=x ->
 15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P ->
 4*Z.of_nat (2*S P+2)+8<=hitY P b c x /\ 15*hitY P b c x+16<=44*4^Z.of_nat (2*S P+2))%Z.
Proof.
 intros Reg B0 B1 C0 C1 O X. pose proof (A_big _ Reg). pose proof (n_A _ Reg).
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4)%Z by lia.
 rewrite !Z.pow_add_r by lia. change (4^4)%Z with 256%Z. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (2*Z.of_nat P+4)%Z by lia.
 set (A:=(4^Z.of_nat P)%Z) in *.
 assert (0<=A*(x-b))%Z by (apply Z.mul_nonneg_nonneg;lia).
 assert (0<=A*b)%Z by (apply Z.mul_nonneg_nonneg;lia).
 replace (A*(32+128*(x-b)))%Z with (32*A+128*(A*(x-b)))%Z by ring.
 assert (A*(x-b)=A*x-A*b)%Z by ring.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) X) as X1.
 replace (A*(15*(12*Z.of_nat P+16+4*x)))%Z with (180*(A*Z.of_nat P)+240*A+60*(A*x))%Z in X1 by ring.
 replace (A*(352*A))%Z with (352*(A*A))%Z in X1 by ring.
 assert (0<=A*Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;lia).
 split;lia.
Qed.
(* the hit value of the visit that goes over, and the child it needs, before any bound on the contact *)
Local Transparent lin3e257_budget.localNext lin3e257_gate.scaleR lin3h15_e504_hist.due lin3e549_second.normalGap lin3e257_gate.outR
 lin3e230_cost.thirdGap lin3e257_div.bill lin3h16_e507_seq.fee lin3e288_reserve.save lowD lin3e288_reserve.hold.
Theorem over_hit k u :
 let P:=upperP k in let d:=rootAge u in let x:=exitPay k (callDate u) (S (S d)) in let y:=hitValue P x (Z.of_N (fee k d)) in
 6<=k -> firstOver k (callDate u) ->
 RegSz P /\ (exists b c,(0<=b /\ 4*b<=4^Z.of_nat P /\ 0<=c /\ 4*c<=4^Z.of_nat P /\ b<=x)%Z /\ y=hitY P b c x) /\
 ((15*y+16<=44*4^Z.of_nat (2*S P+2))%Z -> (0<=y)%Z -> lin3e582_route.childReady (2*S P+2) y).
Proof.
 intros P d x v K F. set (h:=paymentWidth k d). set (y:=exitPay k).
 assert (EC:callDate u=2*d+3) by (unfold callDate,d,rootAge;lia).
 pose proof (proj1 F (2*d+2) ltac:(lia)) as L.
 assert (B:forall q m,(q<=2*d+2)%nat -> m=markerAt 2 q -> (0<=y q m<=M2K k)%Z).
 { intros q m Q M. exact (actual_range k q m (2*d+2) ltac:(lia) Q L M). }
 pose proof (B (2*d+1) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as B1.
 pose proof (B (2*d+2) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as C1.
 assert (O:(y (2*d+1)%nat (S d)<=x)%Z).
 { unfold x,y. rewrite EC,<-!mark_out by lia. unfold lin3h15_e504_update.mark. rewrite !written_value by lia.
   eapply Z.le_trans;[apply later_index;[lia|lia]|].
   eapply Z.le_trans;[apply later_index;[lia|lia]|].
   replace (S (S (S (2*d+1)))) with (S (2*d+3)) by lia. apply older_index;lia. }
 pose proof (max_width _ (root_ok k 0 0 0 ltac:(lia))) as M. change (4*M2K k<=4^Z.of_nat P)%Z in M.
 pose proof (proj1 (regA_PL k 1 ltac:(lia))) as Reg. change (RegSz P) in Reg.
 assert (E:hitValue P x (Z.of_N (fee k d))=hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
 { change (hitValue (dP (lowD k 3)) x (Z.of_N (train_cost (dP (lowD k 3)) (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d))))=
     hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
   rewrite (train_price (lowD k 3) _ _ (root_ok k (k+5) (k+6) 3 ltac:(lia)) (proj1 B1) (proj1 C1)).
   exact (hit_closed P _ _ x Reg). }
 destruct (regular_payment k d K) as (Lw & H).
 assert (Eh:hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x=realHit k d x).
 { unfold lin3h16_e507_bill.realHit. replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
   unfold y. rewrite !rise_mark by lia. reflexivity. }
 split;[exact Reg|]. split.
 { exists (y (2*d+1)%nat (S d)),(y (2*d+2)%nat (S d)). split;[|exact E]. repeat split;[exact (proj1 B1)|lia|exact (proj1 C1)|lia|exact O]. }
 unfold v. rewrite E,Eh. intros Y1 Y0.
 change P with (dP (root k h h 3)).
 apply (lin3x71_child.root_edge _ (dkc (root k h h 3)) (djc (root k h h 3)) (dkk (root k h h 3)));[exact Y0|exact Y1|].
 exact (eq_trans (charge_window k d h h 3 x ltac:(lia) Lw ltac:(lia)) H).
Qed.
(* the same visit up to the edge 15 A <= 352 X, A = 12P+16+4x *)
Theorem over_edge k u :
 let P:=upperP k in let d:=rootAge u in let x:=exitPay k (callDate u) (S (S d)) in
 6<=k -> firstOver k (callDate u) ->
 (15*(12*Z.of_nat P+16+4*x)<=352*4^Z.of_nat P)%Z ->
 lin3e582_route.childReady (2*S P+2) (hitValue P x (Z.of_N (fee k d))).
Proof.
 intros P d x K F X. destruct (over_hit k u K F) as (Reg & (b & c & (B0 & B1 & C0 & C1 & O) & E) & W). fold P d x in Reg,B1,C1,O,E,W.
 pose proof (hit_bandE P b c x Reg B0 B1 C0 C1 O X) as (L & V). rewrite <-E in L,V. apply W;[exact V|lia].
Qed.
End lin3x93_route.

Module lin3xb1_mid.
Import List lin3e41_tow lin3e237_value lin3e257_div lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost lin3r_rules lin3r_round
 lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e27_law lin3e34_tr lin3e276_enter lin3e525_tick lin3e257_gate
 lin3e277_balance lin3c9_glue lin3e103_asc lin3e223_place lin3e280_gap lin3e672_lean lin3e230_enter lin3v12_mid lin3x93_return.
Local Open Scope Z_scope.
Definition midRowC d r rs G g gf := midScan d r rs /\
 readyGap d (rs,G,Some g,Some gf) /\
 lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitValue (dP d) (outR d r (length rs)) (Z.of_N g)) /\ 0<=thirdGap (dP d) gf.
Theorem mid_childC d r rs G g gf s n Y :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 midRowC d r rs G g gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P rs r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros row P x (Scan & (HG & Hg) & W & U) S0 R.
 pose proof Scan as (D & _ & _ & _ & _ & _ & E).
 change (G=(6*lin3e0_fastphi.LpF P)%N) in HG. subst G.
 destruct (mid_labels d r rs s n Y Scan S0 R)
   as (Bs & a & b & h & rho & m & X & M & Z0 & O & Q).
 assert (HP:(2<=P)%nat) by exact (proj1 D).
 change (last (newL P r rs) 0=x) in E. fold P in M,O,Q. rewrite E in O,Q.
 pose proof (proj1 M) as I. replace (PEof P) with (2*S P+2)%nat in I by (unfold PEof;lia).
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia).
 destruct (W (pc3 P) rho (g-4)%N J ltac:(unfold pc3;lia) I ltac:(clear - Hg;lia)
    ltac:(fold P;rewrite Q,N2Z.inj_sub by lia;reflexivity))
    as (ct & u & inc & HC & T).
 assert (Z1:(2*pc3 P+3)%nat=S (Pnx P)) by (unfold pc3,Pnx;lia).
 rewrite Z1 in HC,T.
 assert (HU:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 exists Bs,u,(inc+m)%N.
 refine (conj Z0 (conj (proj1 X) (conj (conj T (child_account P x g rho m ct u inc Hg O Q HC T)) _))).
 exact (enter_merges P s n Y _ g gf Bs a b h rho m ct u inc
    ltac:(clear - HP;lia) X M Hg HC U HU).
Qed.
Local Open Scope nat_scope.
Local Opaque token thirdGap further bigToken.
Theorem mid_walkC d r rs G g gf z R w T :
 let P:=dP d in let x:=lastPaid P r rs in
 midRowC d r rs G g gf ->
 walks (Pnx P) (further P x g gf) z R w T ->
 walks P r (lvOf P (rs,G,Some g,Some gf)::z) R
 (lvOf P (afterCarry P r rs g)::w) T.
Proof.
 intros P x H Child X Y s n S0 E B l F.
 destruct (mid_childC d r rs G g gf s n Y H S0 ltac:(fold P;lia))
   as (Bs & u & m & Labels & Ge & M & Path).
 destruct (child_arrival d r (length rs) G g gf u m (proj2 (proj2 (proj2 H))) M) as [J A].
 pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 H))))))) as L.
 change (x=outR d r (length rs)) in L.
 change (Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (bOf (S (Pnx P)) u)=
   further P (outR d r (length rs)) g gf)%Z in A.
 rewrite <-L in A.
 specialize (Child (Z.of_N (bigToken u m)) (Z.to_N (thirdGap P gf)) u m J eq_refl ltac:(lia)).
 rewrite N2Z.id in Child.
 destruct (Child (ls l (btoks Bs)) (FinS_ls l _ F)) as (Us & b & R0 & Run & Ge2 & V & Gap).
 exists (Us++Bs),b,R0. split.
 - refine (progress_trans _ _ _ _ (Path l (runsZ (Pnx P) z R)) _).
   unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
 - split;[apply Forall_app;exact (conj Ge2 Ge)|]. split;[exact V|].
   rewrite gapsR_app,Gap,<-E,N2Z.id.
   pose proof (proj2 (proj2 M)) as Pay. rewrite <-L in Pay.
   change (Z.of_N (bigToken u m)=token P x g) in Pay.
   unfold afterCarry. fold x. rewrite <-Pay,N2Z.id.
   exact (restore_row _ _ _ _ _ _ (bigToken u m) (runsZ (Pnx P) w T) Labels).
Qed.
End lin3xb1_mid.

Module lin3xi2_visit.
(* Row two, toll missed at a date x = thirdDate h + 3 (0 mod 4).
   The visit passes the row (fee slot woken, word slot left) and is one more ordinary visit of row three, at row three's date h = thirdLength x.
   The tape law itself is lin3e774_pass.train_parent / lin3e774_resume.train_pair (any row); here are its numbers for row two and row three's extra visit. *)
Import lin3r_rules lin3e34_tr lin3e41_tow lin3e227_upper lin3e570_row lin3e566_core lin3e27_geo lin3e38_lvl lin3e20_zone lin3e39_inst lin3e566_stream
 lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e653_start lin3e729_inner lin3e565_seed lin3e565_tail lin3e767_fund
 lin3e774_inside lin3e570_block lin3e570_slots lin3e42_fast lin3e786_clock lin3e786_ready.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL horizonX finalCall lin3e716_iter.rearAfter initialUpper
 rowPrice trainPrice.
Local Notation dTwo k := (secondD k).
Local Notation rTwo k := (initialUpper k).
Local Notation dThree k := (lin3e572_depth.desc (lin3e572_real.thirdData k 0)).
Local Notation rThree k := (lin3e572_depth.base (lin3e572_real.thirdData k 0)).
Section Two.
Variables (k h:nat).
Hypothesis K : 6<=k.
Let x := horizonX k.
Let d := dTwo k.
Let r := rTwo k.
Let t := thirdDate h.
Hypothesis Ph : x=t+3.
Lemma X : lin3e550_first.firstPrice k x. Proof. exact (computed_second k K). Qed.
Lemma hx : thirdLength x=h.
Proof. rewrite Ph. unfold t,thirdDate,thirdLength. symmetry. apply (Nat.div_unique _ _ _ 3);lia. Qed.
Lemma t_mod : t mod 4=1. Proof. unfold t,thirdDate. symmetry. apply (Nat.mod_unique _ _ (2+h));lia. Qed.
Lemma t_local : t=localDate (S h). Proof. exact (lin3e768_prior.date_three h). Qed.
Lemma sizeR : RegA (dP d). Proof. exact (regA_PL k 2 ltac:(lia)). Qed.
Lemma lvD : LvD d. Proof. exact (proj1 (proj1 (lin3e650_second.second_loss k x K X))). Qed.
Lemma fundX i : i<x -> rowFund d r i. Proof. intro I. exact (lin3e596_link.regular_paid3 k x i ltac:(lia) X I). Qed.
Lemma over : (dM d<rowPrice d r x)%Z.
Proof. destruct (proj1 (lin3e650_second.second_loss k x K X)) as (_ & _ & _ & _ & F). exact F. Qed.
Local Transparent rowPrice.
Lemma price_age u : rowPrice d r u=lin3e562_history.lastAt k u.
Proof. unfold rowPrice,lin3e562_history.lastAt,lin3e554_guard.upperValue,d,r. rewrite lin3e566_law.scale3_here,lin3e566_law.offset3_here. reflexivity. Qed.
Local Opaque rowPrice.
Lemma second_wide l : l<=h -> lin3e577_block.widePaid d r l.
Proof.
 intro I. destruct (lin3e577_embed.include_link _ _ _ (lin3e596_link.regular_link k x (lin3e564_request.riseHeight k+3) ltac:(lia) X (le_n _)))
   as (_ & _ & _ & _ & _ & _ & _ & _ & Pay & _).
 exact (Pay l ltac:(change (l<=thirdLength x);rewrite hx;exact I)).
Qed.
Lemma pos_x : (0<=rowPrice d r x)%Z.
Proof.
 pose proof over as O. destruct (price_bounds _ _ _ (fundX 0 ltac:(rewrite Ph;unfold t,thirdDate;lia))) as [A B].
 exact (Z.le_trans _ _ _ (Z.le_trans _ _ _ A B) (Z.lt_le_incl _ _ O)).
Qed.
Lemma ready_room : (forall i,i<=h -> lin3e566_stream.rowReady d r i) /\ (0<=lin3e230_cost.thirdGap (dP d) (savedAt d r t (rowGap d r h)))%Z.
Proof.
 assert (F:lin3e768_prior.threePaid d r h) by (intros i I;apply fundX;rewrite <-t_local in I;lia).
 destruct (lin3e768_prior.extend_ready d r h sizeR (second_wide h (le_n _)) F ltac:(rewrite <-t_local,<-Ph;exact pos_x)) as [A B].
 rewrite <-t_local in B. split;[|exact B].
 intros i I. destruct (Nat.eq_dec i h) as [->|N];[exact A|].
 exact (lin3e577_block.wide_ready d r i sizeR (second_wide i I) (second_wide (S i) ltac:(lia))).
Qed.
(* what the visit hands to row three is row three's own regular input at the date h *)
Local Opaque rowGap feeAt Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N
 Z.of_N lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP
 lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund
 lin3e270_range.span lin3e584_row.profile.
Lemma sent_three : lin3e525_tick.further (dP d) (rowPrice d r x) (feeAt d r t) (savedAt d r t (rowGap d r h))=rowIn (dThree k) (rThree k) h.
Proof.
 pose proof (proj1 ready_room) as Rd. rewrite Ph.
 fold (sentAt d r t (rowGap d r h)).
 rewrite t_local,sent_gap by exact (proj1 (proj2 (proj1 (Rd h (le_n _))))).
 fold (lin3e566_stream.rowSend d r h).
 rewrite (lin3e566_weight.stream_law d r h Rd).
 destruct (lin3e596_link.regular_link k x (lin3e564_request.riseHeight k+3) ltac:(lia) X (le_n _)) as (Next & _).
 change (lin3e572_step.nextRow d (lin3e41_fin.d4K k 0 0 0)) in Next. destruct Next as (_ & B & C).
 unfold rowIn,lin3e566_weight.childTerm.
 change (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) with (lin3e41_fin.d4K k 0 0 0). rewrite B,C.
 assert (E0:rThree k=lin3e572_step.nextBase d r) by reflexivity. rewrite E0. reflexivity.
Qed.
(* row three's one more ordinary visit, at its date h *)
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP
 lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund
 lin3e270_range.span lin3e584_row.profile.
End Two.
End lin3xi2_visit.

Module lin3xy4_slot2.
(* The word above row two takes the visit for every price with 15 A <= 352 X. *)
(* Row two, toll missed at a date x = thirdDate h + 3 (0 mod 4).
   The visit passes the row (fee slot woken, word slot left) and is one more ordinary visit of row three, at row three's date h = thirdLength x.
   The tape law itself is lin3e774_pass.train_parent / lin3e774_resume.train_pair (any row); here are its numbers for row two and row three's extra visit. *)
Import lin3r_rules lin3e34_tr lin3e41_tow lin3e227_upper lin3e570_row lin3e566_core lin3e27_geo lin3e38_lvl lin3e20_zone lin3e39_inst lin3e566_stream
 lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e653_start lin3e729_inner lin3e565_seed lin3e565_tail lin3e767_fund
 lin3e774_inside lin3e570_block lin3e570_slots lin3e42_fast lin3e786_clock lin3e786_ready.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL horizonX finalCall lin3e716_iter.rearAfter initialUpper
 rowPrice trainPrice.
Local Notation dTwo k := (secondD k).
Local Notation rTwo k := (initialUpper k).
Lemma child_at k u p : 6<=k -> u mod 4=1 ->
 let Y:=lin3e229_hit.hitY (lin3e514_deficit.upstairs k) (lin3e562_history.lastAt k (S u)) (lin3e562_history.lastAt k (S (S u))) p in
 (0<=Y)%Z -> (15*Y+16<=44*4^Z.of_nat (lin3e534_size.extent k))%Z -> lin3e582_route.childReady (lin3e534_size.extent k) Y.
Proof.
 intros K U. cbv zeta. destruct (lin3e563_land.asking_ages k u U) as (J & A & C). rewrite A,C. intros N0 Y1.
 destruct (lin3e596_child.regular_child k _ _ p ltac:(lia) J N0) as (w & Wn).
 exact (lin3x71_child.root_edge _ w w 0 _ N0 Y1 Wn).
Qed.
Section Two.
Variables (k h:nat).
Hypothesis K : 6<=k.
Let x := horizonX k.
Let d := dTwo k.
Let r := rTwo k.
Let t := thirdDate h.
Hypothesis Ph : x=t+3.
Hypothesis Cap : (15*(12*Z.of_nat (dP d)+16+4*rowPrice d r x)<=352*4^Z.of_nat (dP d))%Z.
Theorem slot_two_wide : lin3e769_ready.slotReady (dP d) (rowPrice d r x) (feeAt d r t).
Proof.
 pose proof (lin3xi2_visit.sizeR k h K Ph) as Rg. pose proof (lin3xi2_visit.lvD k K) as D. pose proof (lin3e288_class.max_width d D) as W.
 assert (Ov:(dM d<rowPrice d r x)%Z) by exact (lin3xi2_visit.over k K). assert (Fx:forall i,i<x -> rowFund d r i) by exact (lin3xi2_visit.fundX k h K Ph).
 destruct (price_bounds _ _ _ (Fx (S t) ltac:(lia))) as [B0 B1]. destruct (price_bounds _ _ _ (Fx (S (S t)) ltac:(lia))) as [C0 C1].
 pose proof (Z.pow_nonneg 4 (Z.of_nat (dP d)) ltac:(lia)) as Q.
 assert (B2:(4*rowPrice d r (S t)<=4^Z.of_nat (dP d))%Z) by (clear - B1 W;lia).
 assert (C2:(4*rowPrice d r (S (S t))<=4^Z.of_nat (dP d))%Z) by (clear - C1 W;lia).
 assert (O2:(rowPrice d r (S t)<=rowPrice d r x)%Z) by (clear - B1 Ov;lia).
 destruct (lin3x93_route.hit_bandE (dP d) (rowPrice d r (S t)) (rowPrice d r (S (S t))) (rowPrice d r x) (proj1 Rg) B0 B2 C0 C2 O2 Cap) as (Y0 & Y1).
 unfold lin3e769_ready.slotReady,feeAt. cbv zeta. rewrite (lin3e271_full.train_price d _ _ D B0 C0),(lin3e229_hit.hit_closed _ _ _ _ (proj1 Rg)).
 assert (N0:(0<=lin3e229_hit.hitY (dP d) (rowPrice d r (S t)) (rowPrice d r (S (S t))) (rowPrice d r x))%Z) by (clear - Y0;lia).
 revert N0 Y1. rewrite !(lin3xi2_visit.price_age k). intros N0 Y1. exact (child_at k t _ K (lin3xi2_visit.t_mod k h K Ph) N0 Y1).
Qed.
End Two.
End lin3xy4_slot2.
