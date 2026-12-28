(* 22 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle d25_to_s5_absorb e107_to_e472_return e108_to_xv8_fall e110_to_e766_turn e122_to_i44_rear
 e12_to_e12_place e131_to_f79_base e134_to_i06_rear e221_to_e308_gate e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry
 e318_to_i23_rows e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen
 e495_to_e498_short e556_to_i44_tape e573_to_e601_four e623_to_w03_size e702_to_xd9_head e724_to_xv5_poly e726_to_xu2_inst e768_to_ya5_kstop e83_to_e105_model
 e84_to_e734_frozen e9_to_e16_pi ex4_to_xp0_read exi_to_xt2_walk exv_to_exv_dates exv_to_exv_law exv_to_zg_exit f01_to_xw2_walk f10_to_f10_stage
 f57_to_xw7_clock f80_to_xv9_deep h95_to_xx3_read v06_to_x47_face xe2_to_xy4_adic.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.

Module lin3xw9_root.
(* If the first row is still under its ceiling even at marker zero,
   its deadline has not arrived. This proves the deadline bound and
   also puts marker zero over the ceiling at the deadline itself. *)
Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation dM := lin3e41_tow.dM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation increase := lin3e547_product.increase.
Theorem root_safe k t : (6<=k)%nat -> (3<=t)%nat -> valueAt (rD k 0) (rR k 0) (t-3) 0<=dM (rD k 0) -> (4*t<=rootDate k)%nat.
Proof.
 intros K T H. pose proof (lin3exv_edge.root_linked k (rD k 0) (rR k 0) t K (lin3xu0_row.row_is k 0 K ltac:(lia)) T) as Lk.
 destruct (lin3exv_edge.four_between k 0 _ _ ltac:(clear - K;lia) Lk) as [F _].
 pose proof (lin3xu0_row.row_money k 0 K) as M1. rewrite (lin3xu0_row.row_size k 0 K ltac:(clear - K;lia)) in M1.
 rewrite (lin3exv_rows.size_S k 1) in M1.
 set (U:=lin3e38_lvl.PL k 1) in *. set (X:=4^Z.of_nat U) in *.
 pose proof (proj1 (lin3exv_law.mm_big _ (lin3w11_mass.lam_big 0))) as Mb.
 pose proof (lin3w11_rows.size_pow U (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia)))) as XU. fold X in XU.
 set (x:=valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (4*t-1) (2*t)) in *.
 set (x':=valueAt (rD k 0) (rR k 0) (t-3) 0) in *. set (m:=lin3exv_law.mm (lin3e39_inst.lamT 0)) in *.
 set (y:=dM (rD k 0)) in *.
 assert (X1:1<=X) by (unfold X;apply (Z.pow_le_mono_r 4 0);lia).
 assert (G:8*x<=X).
 { clearbody x x' m y X. destruct (Z_le_gt_dec (8*x) X) as [G|G];[exact G|exfalso].
   assert (C:(m-2)*(262144*X^3)*X<(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_lt_mono_pos_l;[nia|lia]).
   assert (B:m*(x'+65*X)<=m*(16384*X^4+65*X)) by (apply Z.mul_le_mono_nonneg_l;(clear - H M1 Mb X1;lia)).
   replace (X^4) with (X^3*X) in B by ring. nia. }
 cut (4*t-1<rootDate k)%nat;[lia|]. apply (proj1 (lin3e548_cut.at_cut k _ _ ltac:(lia) (lin3e671_law.root_date k ltac:(lia)))). apply lin3e547_product.full_limit.
 pose proof (lin3exv_rows.root_mass_at k (4*t-1)%nat (2*t)%nat K ltac:(lia)) as E. fold x in E.
 assert (I:increase (4*t-1)=lin3e555_order.gainAt (lin3e39_inst.lamT 0) (4*t-1) (2*t)).
 { unfold lin3e547_product.increase,lin3e259_index.markerAt. cbv zeta. rewrite Nat.sub_diag,Nat.add_0_l.
   replace ((4*t-1+1)/2)%nat with (2*t)%nat by (apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);(clear - T X X1;lia)). reflexivity. }
 rewrite I,<-E. rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form. change (lin3e39_inst.kapT k 0) with (lin3e38_k2.kap2K k).
 change (lin3e39_inst.lamT 0-1) with 68317413375. change (lin3e223_place.upperP k) with U. fold X.
 pose proof (Z.mod_pos_bound (X-(12*Z.of_nat U+16)) 4 ltac:(clear;lia)) as D2.
 assert (x<=(X-(12*Z.of_nat U+16))/4) by lia. clear - D2 G U X X1 XU x;lia.
Qed.

Lemma before_deadline k h : (6<=k)%nat ->
 valueAt (rD k 0) (rR k 0) h 0<=dM (rD k 0) -> (h<lin3xu0_row.rM k 0)%nat.
Proof.
 intros K H. replace h with (h+3-3)%nat in H by lia.
 pose proof (root_safe k (h+3) K ltac:(lia) H) as R.
 change (lin3xu0_row.rM k 0) with (S ((rootDate k-12)/4)).
 apply le_n_S. apply Nat.div_le_lower_bound;lia.
Qed.

Theorem deadline k L : (6<=k)%nat -> (1<=L)%nat ->
 rowPrice (rD k 0) (rR k 0) (L-1)<=dM (rD k 0) -> (L<=lin3xu0_row.rM k 0)%nat.
Proof.
 intros K P H. destruct (lin3xu0_row.row_is k 0 K ltac:(lia)) as (D & _ & _ & _ & C).
 assert (Z0:valueAt (rD k 0) (rR k 0) (L-1) 0<=rowPrice (rD k 0) (rR k 0) (L-1)).
 { refine (lin3e573_order.mark_order _ _ (L-1) 0 (L-1) ((L-1)/2) D _ (Nat.le_0_l _) (lin3w11_rows.half_le _) (le_n _) (Nat.le_0_l _)).
   unfold lin3e573_order.capital. rewrite C. exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k 0 ltac:(lia))). }
 pose proof (before_deadline k (L-1) K (Z.le_trans _ _ _ Z0 H)). lia.
Qed.
End lin3xw9_root.

Module lin3xw3_low.
(* The price bound applies at every level k >= 6, including the short stack.
   Starting with the lower bound 838, adding three gives 841 times a power of four.
   This dominates the 52 times a power of four needed for the row walk. *)
Local Notation rU := lin3xu0_row.rU.
Local Notation Lk := lin3xw3_top.Lk.
Theorem natlow k : 6<=k -> lin3xw3_top.NatLow k.
Proof.
 intro K. split.
 - apply lin3xw9_root.deadline;[exact K|pose proof (lin3xw7_top.Lk_pos (k-5));lia|].
   pose proof (lin3xw7_top.safe_all k 0 ltac:(lia)) as H. rewrite Nat.sub_0_r in H.
   exact (lin3xu0_row.row_safe k 0 _ ltac:(lia) ltac:(lia) H _ (le_n _)).
 - intros j J h H.
   exact (lin3xu0_row.row_safe k j _ ltac:(lia) ltac:(lia) (lin3xw7_top.safe_all k j J) h ltac:(lia)).
Qed.

Theorem date_bound k j : 6<=k -> j+5<=k -> Lk (k-5-j)<=rU k j.
Proof. intros K J. exact (lin3xw3_top.low_all k K (natlow k K) j J). Qed.
Theorem date_floor6 k j : 6<=k -> j+5<=k -> 49<=rU k j.
Proof. intros K J. exact (Nat.le_trans _ _ _ (lin3xw7_top.Lk_pos _) (date_bound k j K J)). Qed.

(* The same price bound is sharp at the final row. This also
   rules out any carry from it, as a carry needs a multiple of four. *)
Theorem last_date k j : 6<=k -> j+5=k -> rU k j=49.
Proof.
 intros K <-. apply Nat.le_antisymm;[|exact (date_floor6 _ _ K (le_n _))].
 unfold lin3xu0_row.rU. apply lin3xw3_top.limit_most.
 apply lin3xu0_row.over_toll;[exact K|lia|].
 exact (lin3w11_rows.row_paid _ _ _ _ 49 K (lin3xu0_row.row_is _ j K ltac:(lia))
   (lin3xw9_base.high_last j)).
Qed.
End lin3xw3_low.

Module lin3xu0_state.
(* A row keeps its slot if paid or tied. A carry leaves a bare gap.
   Other unpaid slots come with their own reading law. The flag b
   records an extra visit from the preceding row. *)
Import lin3e9_unit lin3e41_tow lin3e227_upper lin3e659_bound lin3e570_row lin3w48_fast.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Opaque lin3e573_order.valueAt wideMarker rowPrice tollL.
Definition lim k j (b:bool) : nat := if b then S (rM k j) else rM k j.
(* A retained row either starts at its deadline, or pays the toll.
   Its last marker is present in both cases. *)
Definition Good k j : Prop :=
 13<=rU k j /\ lin3f34_rows.normalOK (rD k j) (rR k j) (rU k j) (rM k j) /\
 (valueAt (rD k j) (rR k j) (rM k j-1) 0<=AP (dP (rD k j)))%Z.

(* A carry requests one additional turn. A row already in motion can
   always take it. Starting at the deadline requires a paid slot. *)
Definition canRaise k j : Prop :=
 rU k j<rM k j \/
 (tollL (dP (rD k j))<=rowPrice (rD k j) (rR k j) (rU k j))%Z.

Section Extra.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Lemma extra_paid : Good k j -> canRaise k j -> (tollL (dP d)<=rowPrice d r u)%Z.
Proof. clear K J. intros (_ & [H|H] & _) [L|P];lia. Qed.

(* At a tie the new deadline keeps the same starting date. Indeed the
   toll puts the price above the threshold and all earlier prices are low. *)
Theorem extra_ready : canRaise k j -> lin3e729_row.readyRow d r (S j) u (S m).
Proof.
 intro R. apply (lin3xu0_row.ready_at k j (S m) K J).
 destruct (lin3xu0_row.date_stop k j K) as (Um & Stop & Old).
 split;[lia|]. split;[right|exact Old].
 destruct R as [L|Paid].
 - destruct Stop;lia.
 - exact (lin3xu0_row.over_toll k j _ K J Paid).
Qed.
End Extra.
Definition raisedOK k j : Prop := let d:=rD k j in let r:=rR k j in (valueAt d r (rM k j) 0<=AP (dP d))%Z \/ lin3exv_edge.spentMark d r (rM k j).
(* Marker 0 is saved. *)
Lemma saved_pos k j u : 6<=k -> j+4<=k -> 2<=u -> (valueAt (rD k j) (rR k j) u 0<=AP (dP (rD k j)))%Z -> 0<wideMarker (rD k j) (rR k j) u.
Proof. intros K J U V. apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|exact V]. Qed.
End lin3xu0_state.

Module lin3xv6_kind.
(* The date is the first crossing of the ceiling, capped by the deadline.
   At the last date before the deadline the row can still keep marker zero. *)
Import List lin3e38_k2 lin3e39_inst lin3e40_w4 lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e9_unit.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Opaque tollL lin3e671_law.rootDate AP.
Definition price (k j:nat) : Z := rowPrice (rD k j) (rR k j) (rU k j).
Definition top (k j:nat) : Z := (4^Z.of_nat (dP (rD k j)))%Z.
Definition rowToll (k j:nat) : Z := tollL (dP (rD k j)).
Lemma tops P : 976<=P -> (24*Z.of_nat P+64<=4^Z.of_nat P)%Z.
Proof.
 intro H. replace P with (976+(P-976)) by lia. generalize (P-976). intro a. induction a as [|a IH].
 - rewrite Nat.add_0_r. change (Z.of_nat 976) with (4+972)%Z. rewrite Z.pow_add_r by lia. pose proof (Z.pow_gt_lin_r 4 972 ltac:(lia) ltac:(lia)). lia.
 - replace (Z.of_nat (976+S a)) with (1+Z.of_nat (976+a))%Z by lia. rewrite Z.pow_add_r by lia. lia.
Qed.
Lemma past_ceiling k j : 6<=k -> j+4<=k -> rU k j<rM k j -> (top k j<=8*price k j)%Z.
Proof.
 intros K J L. destruct (lin3xu0_row.date_stop k j K) as (_ & [E|D] & _);[lia|]. rewrite (lin3xu0_row.row_ceiling k j K) in D. unfold lin3e586_gain.ceiling in D.
 pose proof (tops _ (lin3xu0_row.row_wide k j K J)) as T. unfold top,price. set (X:=(4^Z.of_nat (dP (rD k j)))%Z) in *.
 pose proof (Z.div_mod (X-(12*Z.of_nat (dP (rD k j))+16)) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (X-(12*Z.of_nat (dP (rD k j))+16)) 4 ltac:(lia)). lia.
Qed.
Lemma before_ceiling k j u : 6<=k -> u<rU k j -> (4*rowPrice (rD k j) (rR k j) u<=top k j)%Z.
Proof. intros K L. destruct (lin3xu0_row.date_stop k j K) as (_ & _ & B). pose proof (B u L). pose proof (lin3xu0_row.row_money k j K). unfold top. lia. Qed.
Lemma ap_two k j : 6<=k -> j+4<=k -> (2*top k j<=AP (dP (rD k j)))%Z.
Proof. intros K J. pose proof (proj1 (lin3xi2_gone.ap_room k j _ _ K (lin3xu0_row.row_is k j K J))) as A. unfold top. pose proof (Z.pow_nonneg 4 (Z.of_nat (dP (rD k j))) ltac:(lia)). lia. Qed.
Theorem zero_low k j : 6<=k -> j+4<=k -> 24<=lin3e671_law.rootDate k -> (forall i,j=S i -> 13<=rU k i) -> (valueAt (rD k j) (rR k j) (rM k j-1) 0<=AP (dP (rD k j)))%Z.
Proof.
 intros K J Cb H. pose proof (ap_two k j K J) as A. refine (Z.le_trans _ _ _ _ A). unfold top. pose proof (lin3xu0_row.row_is k j K J) as R. destruct j as [|i].
 - change (rM k 0) with (S (lin3e668_law.finalCall (lin3e671_law.rootDate k))). replace (S (lin3e668_law.finalCall (lin3e671_law.rootDate k))-1) with (lin3e668_law.finalCall (lin3e671_law.rootDate k)) by (clear;lia).
   exact (lin3exv_dates.ordinary_root k _ _ K R ltac:(lia)).
 - specialize (H i eq_refl). change (rM k (S i)) with (lin3e565_tail.thirdLength (rU k i)). replace (rU k i) with (S (rU k i-1)) by lia.
   refine (lin3exv_dates.ordinary_row k i _ _ _ _ (rU k i-1) K (lin3xu0_row.row_is k i K ltac:(lia)) R ltac:(lia) _). exact (before_ceiling k i (rU k i-1) K ltac:(lia)).
Qed.
End lin3xv6_kind.

Module lin3v23_rowt.
(* The exit at the last slot. Arriving at F1 makes the older word
   alone turn to FV. The other slots have their usual exits. *)
Import lin3f27_link.
Definition botFront4 fr (v:lin3e257_budget.fields) :=
 let '(_,_,a,b):=v in
 match a,b with None,Some _=>match fr with F1=>FV | _=>F1 end | _,_=>botFront fr v end.
End lin3v23_rowt.

Module lin3ze2_plain.
(* The two possible arrivals at the last slot. Both register heads obey
   these bounds. The cost tests and the content of the slot are the same. *)
Import lin3b2_rle lin3e20_zone lin3e105_skel lin3e123_tg lin3e718_object lin3e331_unit lin3e525_tick lin3e714_train lin3e714_step lin3e729_slots
 lin3e93_sweep lin3f10_guard lin3f23_read lin3f27_link lin3i03_meter lin3i42_link lin3xu3_core lin3v23_rowt lin3e131_foldw lin3e136_foldv.
Local Opaque p4.
Definition readable P v :=
 botOKG P (FE,3) v /\ botG (FE,3) v=(botFront FE v,3).

Lemma read_E x mg P v : x<=1 -> rOK mg -> rOK (mg+1) -> 128<=P -> readable P v ->
 readG (frontX x mg P) x (3*P+9) (3*P+12) P mg (botFront FE v) (slotRuns P v).
Proof.
 intros X R R1 L (Bg & Fr) y s Lo Hi H.
 destruct (lin3ya4_miss1.slot_near x mg P v _ X R R1 L Bg Fr y s Lo ltac:(lia) H)
   as (o & l & e & Run & M & D).
 pose proof (lin3ya4_miss1.slotG_le x P v).
 exists o,l,e,(y+lin3ya4_miss1.slotG x P v). split;[exact Run|]. split;[exact M|].
 split;[lia|]. split;[lia|exact D].
Qed.

Lemma read_F1 x mg P v :
 x<=1 -> rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> readable P v ->
 readG (at0 x mg P F1) x (3*P+9) (3*P+12) P mg (botFront4 F1 v) (slotRuns P v).
Proof.
 intros X R R1 L D4 (Bg & Fr) q s Lo Hi H.
 destruct v as [[[n G] a] b]. unfold botOKG,botG,slotRuns in *.
 pose proof (eq_refl:Pnx P=4*P+8) as Nx.
 pose proof (big_price (Pnx P) ltac:(lia)) as Big.
 destruct a as [y|].
 - assert (U:G=sixGap P /\ feeRange P y).
   { destruct b;[destruct Bg as (_ & E & ((A & B) & _) & _);split;[exact E|unfold feeRange;lia]|exact (proj2 (proj2 Bg))]. }
   destruct U as (-> & Ya & Yb).
   destruct (lin3f17_item.paid_train mg K1 (1-x) (proj1 R) ltac:(discriminate) P q s
     L ltac:(lia) ltac:(lia) H) as (a & Tr & Va).
   destruct (unit_end mg P (Pnx P) K1 (1-x) (q+P+1) KE x (q+P+3+(1-x)) a y s
     R L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate)
     (or_introl Ya) Yb ltac:(destruct x as [|[|x]];[| |lia];
       cbn [kend flipH Nat.eqb orb Nat.sub];do 3 f_equal;lia) Tr Va) as (e & O & M).
   pose proof (fullM_motion _ _ _ _ O) as Run.
   destruct b as [g|].
   + destruct Bg as (_ & _ & (_ & Yr) & Pb & Ch & Rb). rewrite Yr in M.
     destruct (lin3v23_word.word_from_E x (mg+1) P g (q+P+3+(1-x)) e
       X R1 L D4 Pb Ch Rb ltac:(lia) ltac:(lia) M) as (z & W & End).
     do 2 eexists. exists z,(q+P+3+(1-x)+2*P+5+x).
     split;[exact (StepM_trans _ _ _ _ _ _ _ Run (vitemVM_ok _ _ _ W))|].
     split;[exact End|]. split;[lia|]. split;[lia|].
     intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),lin3f23_bottom.frozen_rear. reflexivity.
   + injection Fr as Y. rewrite Y in M. do 2 eexists. exists e,(q+P+3+(1-x)).
     split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|].
     intro T. cbn [runsB]. rewrite (view_unit [sixGap P] P y T ltac:(lia)). reflexivity.
 - assert (A:feeRange P G).
   { pose proof (lin3x11_debris.p4_mono P (Pnx P) ltac:(lia)). unfold feeRange.
     destruct b;[destruct Bg as (_ & _ & ((Ga & Gb) & _) & _)|destruct Bg as (((Ga & Gb) & _) & _)];lia. }
   pose proof (lift_any mg (p4 P) (Pnx P) K1 (1-x) q 3 s R (p4_nonneg P) ltac:(lia) H) as Up.
   pose proof (lin3e707_cost.small_cost P q L ltac:(change (q<=limit P);lia)) as Cost.
   destruct (marker_any (mg+1) (p4 (Pnx P)) K1 (1-x) q 3 s G (proj1 R1)
     Big ltac:(lia) ltac:(discriminate) Up ltac:(cbn [mkGc];unfold feeRange in A;lia) (proj2 A))
     as (a & Mk & M).
   assert (Move:vitemV s (VW (WM G))=Some a) by exact Mk.
   pose proof (vitemVM_ok _ _ _ Move) as Run.
   destruct b as [g|].
   + destruct Bg as (_ & _ & (_ & Gr) & Pb & Ch & Rb). rewrite Gr in M.
     destruct (lin3v23_word.lone_word (mg+1) P (1-x) (S q) a g ltac:(lia)
       (proj1 R1) L D4 Ch ltac:(lia) ltac:(lia) Pb Rb M) as (z & W & End).
     replace (1-(1-x)) with x in End by lia.
     do 2 eexists. exists z,(S q+(1-x)+(2*P+3)+3).
     split;[exact (StepM_trans _ _ _ _ _ _ _ Run (vitemVM_ok _ _ _ W))|].
     split;[exact End|]. split;[lia|]. split;[lia|].
     intro T. cbn [runsA]. rewrite trailRuns_den,lin3f23_bottom.frozen_rear. reflexivity.
   + destruct Bg as ((_ & Gr) & _). rewrite Gr in M.
     do 2 eexists. exists a,(S q). split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|].
     intro T. cbn [runsA runsB]. rewrite trailRuns_den,markers. reflexivity.
Qed.
Import lin3e41_tow lin3e725_tag lin3e766_roll.
Definition edgeF (f f1 fr:front) := match fr with F1=>f1 | _=>f end.

(* The first marker absorbs FV for free. All the other markers count one.
   The suffix is arbitrary, provided its two possible arrivals are known. *)
Lemma prefix head mg P gs h S0 f f1 fr q s gr rm :
 128<=P -> 1<=h -> length gs=h -> Forall (lin3e715_saved.taggedGap P) gs ->
 readG (frontX head mg P) head gr rm P mg f S0 ->
 readG (at0 head mg P F1) head gr rm P mg f1 S0 ->
 rOK mg -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q+h-gapAdj fr h ->
 q+h+rm<=limit P -> at0 head mg P fr q s ->
 exists o l e y,StepM s o l e /\ at0 head (mg+1) (Pnx P) (edgeF f f1 fr) y e /\
 q+h-gapAdj fr h<=y+1 /\ y<=q+h+gr /\
 forall T,den (trailRuns gs (S0 T)) 0inf=o (den T 0inf).
Proof.
 intros L H1 Len Tags E F R Lo64 Lo Hi H.
 destruct (gaps_head head mg P fr _ q s (proj1 R) L Tags Lo64 ltac:(rewrite Len;lia) H)
   as (a & Run & At).
 rewrite Len in At.
 assert (Read:readG (at0 head mg P (afterGaps fr h)) head gr rm P mg (edgeF f f1 fr) S0).
 { destruct h;[lia|]. destruct fr;[|exact F|];
     intros w b Low High B;exact (E w b Low High (or_introl B)). }
 destruct (Read (q+h-gapAdj fr h) a Lo ltac:(lia) At)
   as (o & l & e & y & Last & M & A & B & D).
 do 2 eexists. exists e,y. split;[exact (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ Run) Last)|].
 split;[exact M|]. split;[exact A|]. split;[lia|].
 intro T. rewrite trailRuns_den,markers,D. reflexivity.
Qed.

Theorem without_turn head d r u h S0 f f1 mg fr q s gr rm :
 let P:=dP d in
 128<=P -> 2<=h -> pricesFit d r u h ->
 readG (frontX head mg P) head gr rm P mg f S0 ->
 readG (at0 head mg P F1) head gr rm P mg f1 S0 ->
 rOK mg -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+37)<=q+h ->
 q+h+rm<=limit P -> at0 head mg P fr q s ->
 exists o l e y,StepM s o l e /\ at0 head (mg+1) (Pnx P) (edgeF f f1 fr) y e /\
 q<=y<=q+h+gr /\ forall T,den (afterPasses d r u h u (S0 T)) 0inf=o (den T 0inf).
Proof.
 intros P L H2 (Len & Tags) E F R Lo64 Lo Hi H.
 pose proof (gapAdj_le fr h) as Adj.
 destruct (prefix head mg P _ h S0 f f1 fr q s gr rm L ltac:(lia) Len Tags E F R Lo64
   ltac:(lia) Hi H) as (o & l & e & y & Run & M & A & B & D).
 exists o,l,e,y. split;[exact Run|]. split;[exact M|]. split;[lia|].
 unfold afterPasses. rewrite Nat.sub_diag. exact D.
Qed.
End lin3ze2_plain.

Module lin3xy0_link.
(* A row stores its slot at the cut x or at x+1, then runs one turn
   per date until its deadline. The same description covers both heads. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound lin3e716_iter lin3e766_roll lin3e725_tag lin3f10_guard lin3f80_f55_rows lin3xu3_core.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Opaque wideMarker.
Definition deadline m (b:bool) := if b then S m else m.
Definition next (short:bool) (f f1:lin3f27_link.front) (b:bool) fr :=
 if short then if b then f else lin3ze2_plain.edgeF f f1 fr else f.

Definition readAt P c (b:bool) advance bound fr fo B : Prop :=
 forall mg q s,(1<=mg)%Z -> 64<=q ->
 Z.to_nat (mg-536870912)+(Pnx P+37)<=q+advance*(P+3) ->
 q+bound+4<=limit P -> at0 (head c) mg P fr q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\
   at0 (head c) (mg+1) (Pnx P) fo y e /\
   q+(if b then P+2 else 0)<=y<=q+bound /\
   forall T,den (B T) 0inf=o (den T 0inf).

Section Read.
Variables (d:ldat) (r:Z) (x m:nat).
Local Notation h := (x/2).
Local Notation P := (dP d).
Definition height (c b:bool) :=
 let g:=rowGrow d r x (deadline m b) in if andb b (negb c) then S g else g.
Definition rowRead a c b S0 f f1 fr :=
 readAt P c b (deadline m b-S x) (height c b) fr (next (a=?m) f f1 b fr)
   (fun T=>afterPasses d r a h (deadline m b) (S0 T)).

(* All earlier turns retain their last marker. Only the extra turn
   may have spent it. In that case the previous marker is positive
   by the bounds in spentMark. *)
Definition lastOK b fr := 0<wideMarker d r (deadline m b-1) \/
 (b=true /\ fr<>FV /\ lin3exv_edge.spentMark d r m).
(* Neither the deadline nor the head occurs in this invariant. *)
Definition turns a := lin3e42_fast.RegA P /\ plainRow d r /\ lin3e318_three.rapid d /\
 lin3e695_drop.linedUp d /\ lin3f56_lean.clearOK d r a /\ exists i,dlam d=lin3e39_inst.lamT i /\
 forall t,canKeep d r (a+t) (savedCount d r a h t).
Lemma latest a M : a<M -> savedCount d r a h (M-a)=wideMarker d r (M-1).
Proof.
 intro L. replace (M-a) with (S (M-a-1)) by lia. cbn [savedCount]. f_equal. lia.
Qed.
Lemma scan c b a fr mg q s : let M:=deadline m b in
 9<=x -> x<=a -> a<=m -> a<M -> pricesFit d r a h -> turns a -> lastOK b fr ->
 rOK mg -> 64<=q -> q+(M-a)*(P+3)+h+2<=limit P -> at0 (head c) mg P fr q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontX (head c) mg P y e /\
   q+(M-a)*(P+3)+h<=y+1 /\ y<=q+(M-a)*(P+3)+h+extra c fr /\
   forall B,den (afterPasses d r a h M B) 0inf=o (den B 0inf).
Proof.
 intros M X Xa Am L Fit (Reg & Pl & Rp & Li & Cl & i & El & Keep) Last R0 Q Hi H.
 assert (Ok:lin3h97_row.rowOK d r a).
 { split;[pose proof (proj1 (proj1 Reg));lia|].
   exact (conj Li (lin3f56_lean.lean_triple d r a Pl Rp ltac:(lia) Cl)). }
 assert (Final:0<wideMarker d r (M-1) \/ lin3exv_edge.spentMark d r (M-1)).
 { destruct Last as [Pos|(E & _ & Sp)];[left;exact Pos|].
   subst b. unfold deadline in M. right. replace (M-1) with m by (unfold M;lia). exact Sp. }
 destruct (lin3xf5_scan.through d r i a h M Pl Rp El Cl ltac:(lia) L Keep Fit Final) as (G & Tg).
 refine (pass_front c mg d r a h M fr q s R0 Ok L G Tg _ Q Hi H).
 destruct Last as [Pos|(_ & Nf & _)];[left;rewrite latest by lia;exact Pos|right;exact Nf].
Qed.

(* Moving the slot forward one date buys exactly one turn of work. *)
Definition credit a := (a-x)*(P+3)+3*P+10.
Theorem read_slot a c b S0 f f1 fr gr rm :
 9<=x -> 128<=P -> x<=a<=S x -> a<=m -> pricesFit d r a h ->
 (a<deadline m b -> turns a /\ lastOK b fr) ->
 gr<=credit a -> rm<=credit a+2 ->
 (forall mg,rOK mg -> rOK (mg+1) ->
   readG (frontX (head c) mg P) (head c) gr rm P mg f S0 /\
   readG (at0 (head c) mg P F1) (head c) gr rm P mg f1 S0) ->
 rowRead a c b S0 f f1 fr.
Proof.
 intros X Big Aa Am Fit Path Gr Rm Rd mg q s R Q Lo Hi H.
 set (M:=deadline m b) in *.
 assert (R0:rOK mg) by (unfold rOK;lia).
 destruct (Rd mg R0 ltac:(unfold rOK;lia)) as (Eread & Fread).
 assert (H2:2<=h) by (apply Nat.div_le_lower_bound;lia).
 assert (AM:a<=M) by (unfold M,deadline;destruct b;lia).
 pose proof (Nat.mul_le_mono_r (M-S x) (M-a) (P+3) ltac:(lia)) as Turns.
 assert (Growth:rowGrow d r x M=savedCount d r x h (M-x)+(M-a)*(P+3)+h+credit a).
 { assert (Cost:(M-x)*(P+3)=(M-a)*(P+3)+(a-x)*(P+3))
     by (rewrite <-Nat.mul_add_distr_r;f_equal;lia).
   unfold rowGrow,credit. rewrite Cost. lia. }
 assert (Height:rowGrow d r x M<=height c b)
   by (unfold height;fold M;destruct (andb b (negb c));lia).
 destruct (Nat.eq_dec a M) as [Eq|Lt].
 - assert (E:b=false) by (unfold M,deadline in Eq;destruct b;[lia|reflexivity]).
   subst b. change (a=m) in Eq.
   replace (M-a) with 0 in Turns,Growth by (unfold M,deadline;lia).
   rewrite Nat.mul_0_l in Turns,Growth.
   destruct (lin3ze2_plain.without_turn (head c) d r a h S0 f f1 mg fr q s gr rm
     Big H2 Fit Eread Fread R0 Q ltac:(lia) ltac:(lia) H)
     as (o & l & e & y & Run & At & Y & Out).
   exists o,l,e,y. split;[exact Run|]. split.
   + unfold next. rewrite (proj2 (Nat.eqb_eq _ _) Eq). exact At.
   + split;[lia|]. intro T. unfold M,deadline. rewrite <-Eq. exact (Out T).
 - assert (L:a<M) by lia. destruct (Path L) as (Ok & Last).
   destruct (scan c b a fr mg q s X (proj1 Aa) Am L Fit Ok Last R0 Q ltac:(unfold credit in *;lia) H)
     as (o1 & l1 & e1 & w & Run1 & Arr & W1 & W2 & D1).
   assert (Space:q+(M-a)*(P+3)+h+extra c fr+credit a<=q+height c b).
   { assert (Pos:b=false -> 0<savedCount d r x h (M-x)).
     { intro E. rewrite latest by lia. destruct Last as [G|(B & _)];[exact G|congruence]. }
     assert (Adj:extra c fr<=1) by (destruct c,fr;cbn [extra];lia).
     unfold height. fold M. rewrite Growth. destruct b.
     - destruct c;[replace (extra true fr) with 0 by (destruct fr;reflexivity)|];cbn [andb negb];lia.
     - specialize (Pos eq_refl). cbn [andb]. lia. }
   destruct (Eread w e1 ltac:(lia) ltac:(lia) Arr)
     as (o2 & l2 & e & y & Run2 & At & Y1 & Y2 & D2).
   do 2 eexists. exists e,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|].
   split.
   + assert (Next:next (a=?m) f f1 b fr=f).
     { unfold next. destruct b;[destruct (a=?m);reflexivity|]. change (a<m) in L.
       rewrite (proj2 (Nat.eqb_neq a m) ltac:(lia)). reflexivity. }
     rewrite Next. exact At.
   + pose proof (Nat.mul_le_mono_r 1 (M-a) (P+3) ltac:(lia)).
     split;[destruct b;lia|]. intro T. rewrite D1,D2. reflexivity.
Qed.

End Read.
End lin3xy0_link.

Module lin3xt0_krow.
(* The original slot. A paid turn supplies both the forward pass
   and the saved-marker invariant used by the reader. *)
Import List lin3e41_tow lin3e570_row lin3e565_seed lin3e565_tail lin3e729_caller lin3e729_slots lin3f27_link lin3v23_rowt lin3ze2_plain.
Local Opaque rowPrice returnFields lin3e227_upper.tollL.
Theorem read_returned d r i u m c b fr :
 let P:=dP d in let v:=returnFields d r u in
 lin3f59_rows.basicRow d r u -> 9<=u -> u<=m ->
 (u<lin3xy0_link.deadline m b ->
   lin3e729_row.readyRow d r i u (S m) /\ lin3f56_lean.clearOK d r u /\
   (lin3e227_upper.tollL P<=rowPrice d r u)%Z /\ lin3xy0_link.lastOK d r m b fr) ->
 lin3xy0_link.rowRead d r u m u c b (slotRuns P v) (botFront FE v) (botFront4 F1 v) fr.
Proof.
 intros P v (R & Pl & Fund) U L Path.
 assert (Big:128<=P) by (unfold P;pose proof (proj1 (proj1 R));lia).
 pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3e735_read.marker_room d R (lin3e288_class.max_width _ (proj1 (proj1 Pl)))) as Room.
 pose proof (lin3e735_train.original_prices d r u Pl ltac:(lia) Room (Fund (u-1) ltac:(lia))) as Fit.
 apply (lin3xy0_link.read_slot d r u m u c b _ _ _ fr (3*P+9) (3*P+12) U Big ltac:(lia) L Fit).
 - intro Need. destruct (Path Need) as (Rd & Cl & Tl & Last). split;[|exact Last].
   destruct (Rd ltac:(lia)) as (_ & El & Rp & _ & Li & _).
   refine (conj R (conj Pl (conj Rp (conj Li (conj Cl _))))).
   exists i. exact (conj El (lin3e771_retry.paid_keep d r i u m Rd L Tl)).
 - unfold lin3xy0_link.credit. rewrite Nat.sub_diag,Nat.mul_0_l. fold P. lia.
 - unfold lin3xy0_link.credit. rewrite Nat.sub_diag,Nat.mul_0_l. fold P. lia.
 - intros mg R0 R1.
   assert (Sl:readable P v).
   { pose proof (third_tail u U). set (j:=thirdLength u) in *.
     destruct (lin3w12_rowg.slot_any d r j (u-thirdDate j) u R D4
       (proj1 (proj2 (proj1 (proj1 Pl)))) ltac:(lia) ltac:(lia)
       (fun a=>lin3i12_fee.basic_early d r u a Pl Fund)) as (Ok & Out).
     split;[exact Ok|]. fold v in Out.
     destruct v as [[[n G] [y|]] [g|]];try reflexivity. now inversion Out. }
   assert (D:lin3f80_f55_rows.head c<=1) by (destruct c;cbn [lin3f80_f55_rows.head];lia).
   exact (conj (read_E _ mg P _ D R0 R1 Big Sl) (read_F1 _ mg P _ D R0 R1 Big D4 Sl)).
Qed.
End lin3xt0_krow.

Module lin3xv4_state.
(* A single composition law for ordinary rows and the line. *)
Import lin3e20_zone lin3f27_fold lin3xu0_state lin3xv4_link.
Definition erowB k j b := let d:=lin3xu0_row.rD k j in let r:=lin3xu0_row.rR k j in
 let u:=lin3xu0_row.rU k j in lin3f27_link.rowRuns d r u (lim k j b) (lin3e729_caller.returnFields d r u).
(* Compose the reader of the first row with the remaining stack.
   The upper bound adds. The lower bound of the first row survives. *)
Lemma stack_cons P c b b1 n g h advance f mid out B C :
 128<=P -> lin3xy0_link.readAt P c b advance g f mid B ->
 stackRead (Pnx P) c b1 n h mid out C ->
 stackRead P c b (S n) (g+h) f out (fun T=>B (C T)).
Proof.
 intros Big Row Tail mg q s M Lo Hi At. cbn [liftP] in Lo|-*.
 replace (mg+Z.of_nat (S n))%Z with (mg+1+Z.of_nat n)%Z in Lo|-* by lia.
 pose proof (lin3i49_form.lift_le n (Pnx P)) as LL.
 pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as LM.
 destruct (Row mg q s M ltac:(unfold Pnx in LL,Lo;lia)
   ltac:(apply Nat.le_trans with q;[lia|apply Nat.le_add_r]) ltac:(lia) At)
   as (o & l & e & y & R & E & W & D).
 destruct (Tail (mg+1)%Z y e ltac:(lia) ltac:(lia) ltac:(lia) E)
   as (o' & l' & e' & y' & R' & E' & W' & D').
 do 3 eexists. exists y'. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ R R')|].
 split;[exact E'|]. split;[clear - W W';lia|]. intro T. rewrite D,D'. reflexivity.
Qed.
Lemma stack_empty P c b f : stackRead P c b 0 0 f f (fun T=>T).
Proof.
 intros mg q s _ _ _ At. do 2 eexists. exists s,q.
 split;[exact (lin3f79_base.vtrainC_okL [] s s eq_refl)|].
 rewrite Z.add_0_r. split;[exact At|]. split;[lia|reflexivity].
Qed.
End lin3xv4_state.

Module lin3e764_frame.
(* The next row's deadline is exactly the number of complete blocks
   at the current stopping date. Only those blocks have to be paid. *)
Import List lin3e437_six lin3e554_source lin3e562_fields lin3e565_seed lin3e565_tail lin3e566_core lin3e572_step lin3e572_depth lin3e573_guard lin3e583_block
 lin3e583_depth lin3e597_fund lin3e601_four lin3e617_path lin3e648_mark lin3e650_root lin3e653_start lin3e687_link lin3e763_chain lin3xu0_row.
Local Opaque horizonX rU.
Fixpoint parents k j : chain :=
 match j with
 | 0 => []
 | S i => parents k i ++ [(rD k i,rR k i)]
 end.

Lemma parents_above k i : 6<=k -> parents k (S (S i))=leaders k i.
Proof.
 intro K. induction i as [|i IH].
 - change ([(rD k 0,rR k 0);(rD k 1,rR k 1)] =
    [(rD k 0,rR k 0);(rD k 1,nextBase (secondD k) (initialUpper k))]).
   rewrite (start_regular k _ K (computed_second k K)). reflexivity.
 - change (parents k (S (S i))++[(rD k (S (S i)),rR k (S (S i)))]=leaders k (S i)).
   rewrite IH. reflexivity.
Qed.

Lemma link_paid I f g :
 routeLink I f g -> forall i,i<=limit g -> routePaid (desc f) (base f) i.
Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & T & _). exact T. Qed.

Lemma row_paid k j : 6<=k -> j+5<=k ->
 forall l,l<=thirdLength (rU k j) -> routePaid (rD k j) (rR k j) l.
Proof.
 intros K J l L.
 pose proof (computed_second k K) as X.
 pose proof (first_links k _ _ (nextHeight k+3) K X (computed_third k K) (le_n _)) as A.
 destruct j as [|[|i]].
 - exact (link_paid _ _ _ (A 0 ltac:(lia)) l L).
 - pose proof (link_paid _ _ _ (A 1 ltac:(lia)) l L) as P.
   change (routePaid (rD k 1) (nextBase (secondD k) (initialUpper k)) l) in P.
   rewrite (start_regular k _ K X) in P. exact P.
 - pose proof (row_facts k i (k-i-6) ltac:(lia)) as H.
   refine (lin3e648_mark.row_four k i _ _ K ltac:(lia) H (localDate l) _ _).
   + destruct (slot_offsets (localDate l)
       ltac:(symmetry;apply (Nat.mod_unique _ _ (1+l));unfold localDate;lia)) as (B & C & _).
     exact (eq_trans (eq_sym B) C).
   + intros v V. apply (lin3xu0_row.row_fund k (S (S i)) K ltac:(lia)).
     pose proof (lin3xw3_low.date_floor6 k _ K J) as B.
     pose proof (third_tail (rU k (S (S i))) ltac:(lia)).
     unfold thirdDate,localDate in *. lia.
Qed.

(* The second row runs to its own stopping date. Higher rows run
   through the deadline given by their parent. *)
Definition through k j := match j with 0 => horizonX k | S _ => rM k j end.

Theorem carry_frame k j : 6<=k -> j+4<=k ->
 clockAt (parents k j) (through k j)<=horizonX k /\ due (parents k j) (through k j).
Proof.
 intros K J. induction j as [|j IH];[exact (conj (le_n _) I)|].
 destruct (IH ltac:(lia)) as [Clock Due].
 assert (U:rU k j<=through k j) by (destruct j;[apply le_n|exact (proj1 (date_stop k _ K))]).
 assert (B:j+5<=k) by lia.
 pose proof (lin3xw3_low.date_floor6 k _ K B) as F.
 assert (E:thirdDate (thirdLength (rU k j))<=through k j) by
    exact (Nat.le_trans _ _ _ (proj1 (third_tail (rU k j) ltac:(lia))) U).
 change (clockAt (parents k j++[(rD k j,rR k j)]) (thirdLength (rU k j))<=horizonX k /\
         due (parents k j++[(rD k j,rR k j)]) (thirdLength (rU k j))).
 rewrite clock_snoc. split.
 - exact (Nat.le_trans _ _ _ (lin3e619_join.earlier_clock _ _ _ E) Clock).
 - exact (due_tail _ _ _ _ (lin3e619_join.paid_prefix _ _ _ E Due) (row_paid k j K B)).
Qed.
End lin3e764_frame.

Module lin3xf4_cut.
(* One row left unpaid at an even first date.
   spent_visit: when the price is below the toll and in the train band (15*charge <= 352*4^P), at an even date with a fee slot, the visit sells the gap
   and lowers the fee (lin3e774_walk.train_walk), and leaves the row ready for the next date. *)
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e551_read lin3e525_tick lin3e570_row lin3e664_prefix lin3e665_align lin3e672_lean lin3e659_bound lin3e716_rear
 lin3e729_slots lin3e695_turn lin3e9_unit.
Local Notation rapid := lin3e318_three.rapid.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation trainPrice := lin3e774_inside.trainPrice.
Local Notation MRof := lin3e34_tr.MRof.
Lemma half_even y : y mod 2=0 -> S y/2=y/2.
Proof. intro E. pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.div_mod (S y) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S y) 2 ltac:(lia)). lia. Qed.
(* the slot after one spent visit: the gap is sold for the fee word, the fee is lowered *)
Definition spendSlot (d:ldat) (y:Z) (v:lin3e257_budget.fields) : lin3e257_budget.fields :=
 let '(n,_,a,_):=v in
 (n,Z.to_N ((128*4^Z.of_nat (dP d)+1)*y+lin3e27_merge.OGc (S (dP d)) (lin3e9_unit.KR (dP d)) true),None,
  match a with Some g => Some (Z.to_N (Z.of_N g-4-MRof (dP d) y)) | None => None end).
(* first date x: the fee slot is there, the price is in the train band, below the toll, and the fee covers it *)
Theorem spent_visit d r x z R j g :
 viable d r -> rapid d -> durable d r x -> markedFrom d r x -> 0<x -> x mod 2=0 ->
 trainPrice d (rowPrice d r x) -> (rowPrice d r x<tollL (dP d))%Z -> (MRof (dP d) (rowPrice d r x)<=Z.of_N g-4)%Z ->
 present d r x z -> visible z=(j,lin3e525_tick.sixGap (dP d),Some g,None) ->
 exists w,walks (dP d) (rowIn d r x) z R w (runsZ (Pnx (dP d)) (List.tl z) R) /\
  kept d r (S x) (S x/2) (runsZ (Pnx (dP d)) (List.tl z) R) w
   (slotRuns (dP d) (spendSlot d (rowPrice d r x) (visible z)) (runsZ (Pnx (dP d)) (List.tl z) R)).
Proof.
 intros V Rap Du Mk X0 Ev Band Lt Room Z0 View. set (T:=runsZ (Pnx (dP d)) (List.tl z) R).
 pose proof (proj2 Z0) as Stock. unfold lin3e558_quiet.stocked in Stock. rewrite View in Stock.
 assert (W:(4100<=g)%N) by exact (proj1 (proj2 Stock)).
 pose proof (lin3e732_parent.clock_keep d r x z R Z0) as Old. rewrite View in Old. fold T in Old.
 pose proof (lin3e774_walk.train_walk d r x z g T V Du Mk Z0 Band W Room) as Act. cbv zeta in Act.
 assert (Eq:runsZ (dP d) z R=runsZ (dP d) [(lin3e594_prefix.passGaps d r x (x/2)++[lin3e525_tick.sixGap (dP d)],Some g,None)] T).
 { rewrite (proj2 Old). cbn [runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 rewrite View,(half_even x Ev). eexists. split;[exact (lin3v09_root.walk_tail (dP d) _ z R _ T _ T Eq Act)|]. split.
 - destruct (lin3e664_prefix.usable d r x V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r x) (x/2)) as [J|J].
   + pose proof (proj1 (lin3e695_edge.first_iff d r x V Rap) (or_introl J)) as B. change (tollL (dP d)<=rowPrice d r x)%Z in B. lia.
   + replace (x/2) with (wideMarker d r x) by lia. exact Good.
 - cbn [runsZ]. rewrite lin3e323_base.split_trail. unfold lin3e767_walk.spentSlot,spendSlot. reflexivity.
Qed.
(* The row left unpaid at its first date x and spent there: the conditions, the word it then starts with, and its date S x. *)
End lin3xf4_cut.

Module lin3xf4_slot.
(* The slot of a row left unpaid at an even date, for any row d r and any first date S (thirdDate j). *)
(* the slot itself; from the date alone (spent_even) *)
Import List lin3e669_align lin3e722_cap lin3e723_intro lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e41_tow lin3m2_ahalf lin3r13_psi lin3e9_unit
 lin3e20_zone lin3e38_lvl lin3e93_sweep lin3e725_tag lin3e570_block lin3e722_price lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge
 lin3e724_tok lin3e565_pass lin3e34_tr lin3f27_link lin3e767_fund.
Local Opaque p4.
Theorem spent_paid d r j : let P:=dP d in let x:=S (thirdDate j) in
 lin3e725_tag.plainRow d r -> RegA P -> (2<=dlam d)%Z -> (forall i,1<=i<x -> lin3e722_price.earlyPrice P (rowPrice d r i)) ->
 (0<=rowPrice d r x<=11*4^Z.of_nat P)%Z ->
 lin3i42_link.botOKG P (FE,3) (lin3f34_rows.paidFields P (rowPrice d r x) (slotFee d r x)).
Proof.
 intros P x Pl R L2 Pay Yb.
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 pose proof (proj1 (proj1 R)) as L976. assert (L128:128<=P) by lia.
 assert (D4:P mod 4=0) by exact D. pose proof (proj1 Yb) as Y0.
 assert (Tj:thirdLength x=j).
 { unfold x,thirdLength,thirdDate. pose proof (Nat.div_mod (S (9+4*j)-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (9+4*j)-9) 4 ltac:(lia)). lia. }
 assert (Y:x=S (thirdDate j)) by reflexivity.
 assert (Ym:(rowPrice d r x mod 4=3)%Z).
 { exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)). }
 assert (H4:thirdDate j=localDate j+4) by (unfold thirdDate,localDate;lia).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate j)) ltac:(lia)) (Pay (S (S (localDate j))) ltac:(lia)) (Pay (localDate j+3) ltac:(lia))) as B.
 assert (W:priceB P (savedAt d r (thirdDate j) (rowGap d r j)) /\ residueB P (savedAt d r (thirdDate j) (rowGap d r j))=3).
 { rewrite <-(kept_gap d r j L2).
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   rewrite <-Y. exact (lin3x04_spent.saved_price2 P _ _ _ R D (Pay (thirdDate j) ltac:(unfold x,thirdDate;lia)) Yb B). }
 destruct W as (Pb & Rb).
 destruct (lin3x04_gap.gap_large2 P (rowPrice d r x) 0 R D4 L128 (conj Yb Ym) ltac:(lia)) as ((G0 & G1) & Gr).
 assert (Eg:Z.to_N (Z.of_N (slotFee d r x)-4-MRof P (rowPrice d r x))=savedAt d r (thirdDate j) (rowGap d r j)).
 { unfold slotFee. cbv zeta. rewrite Tj. fold P. unfold savedAt,save. fold P. cbv zeta. rewrite <-Y. unfold MRof. apply f_equal.
   repeat match goal with |- context[Z.of_N ?a] => generalize (Z.of_N a) end.
   repeat match goal with |- context[Z.of_nat (cOv ?a)] => generalize (Z.of_nat (cOv a)) end.
   repeat match goal with |- context[psi ?a ?b] => generalize (psi a b) end.
   generalize (PEc (S P) (KR P) true),(128*4^Z.of_nat P*rowPrice d r x)%Z. clear. intros. lia. }
 unfold lin3f34_rows.paidFields,lin3e767_walk.spentSlot. rewrite Eg.
 cbn [lin3i42_link.botOKG].
 split;[reflexivity|]. split;[exact D4|]. split.
 - unfold lin3e722_place.priceA. split;[|exact Gr]. split.
   + rewrite p4_eq. pose proof (og_full P R) as O. cbv zeta in O.
     assert (A1:(1<=4^Z.of_nat P)%Z) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(clear;lia) ltac:(clear - L128 P;lia));(clear - H P;lia)).
     revert A1 O Y0. generalize (OGc (S P) (KR P) true) (rowPrice d r x) (4^Z.of_nat P)%Z. clear. intros O1 b A A1 O Y0.
     assert (J0:(0<=(128*A+1)*b+O1)%Z) by nia.
     rewrite (Z2N.id _ J0). nia.
   + assert (Q:(64*p4 (2*P+4)<=p4 (Pnx P))%Z).
     { unfold Pnx. replace (4*P+8) with ((2*P+4)+(2*P+4)) by (clear - P;lia). assert (N3:3<=2*P+4) by lia. revert N3. generalize (2*P+4). intros n N3.
       rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by (clear - N3;lia).
       assert (S6:(4^3<=4^Z.of_nat n)%Z) by (apply Z.pow_le_mono_r;(clear - N3;lia)).
       change (4^3)%Z with 64%Z in S6. revert S6. generalize (4^Z.of_nat n)%Z. clear. intros. nia. }
     revert G1 Q. generalize (p4 (Pnx P)) (p4 (2*P+4)). clear. intros. lia.
 - split;[exact Pb|]. split;[exact (proj1 (proj2 R))|exact Rb].
Qed.
Theorem spent_even d r x : lin3e725_tag.plainRow d r -> RegA (dP d) -> (2<=dlam d)%Z -> (forall i,1<=i<x -> lin3e722_price.earlyPrice (dP d)
   (rowPrice d r i)) ->
 12<=x -> x mod 4=2 -> (rowPrice d r x<lin3e227_upper.tollL (dP d))%Z ->
 lin3i42_link.botOKG (dP d) (FE,3) (lin3f34_rows.paidFields (dP d) (rowPrice d r x) (slotFee d r x)).
Proof.
 intros Pl R L2 Pay X12 M4 Tl. pose proof (spent_paid d r (thirdLength x)) as C.
 assert (Y:x=S (thirdDate (thirdLength x))).
 { unfold thirdLength,thirdDate. pose proof (Nat.div_mod x 4 ltac:(clear;lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(clear;lia)).
   pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(clear;lia)). lia. }
 cbv zeta in C. rewrite <-Y in C. apply (C Pl R L2 Pay). pose proof (lin3x04_spent.toll_eleven (dP d) R) as Te. split;[|clear - Te Tl;lia].
 pose proof (proj1 Pl) as V. pose proof (Nat.Div0.mul_div_le x 2).
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V ltac:(lia))).
Qed.
End lin3xf4_slot.

Module lin3xu8_pass.
(* A paid row or a tie retains its original slot. *)
Import lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_row lin3e766_view.
Theorem pass_row d r i u m A c z R :
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A -> 9<=u ->
 lin3e647_price.priceStop d r m u -> readyRow d r i u m ->
 lin3f34_rows.normalOK d r u m -> A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3f27_link.rowRuns d r u m (returnFields d r u) R) m [] dst.
Proof.
 intros Fl Walk U9 Stop Ready Normal Start Out.
 destruct (retry_row _ d r i u m R z c [] Fl Walk U9 Stop Ready
   ltac:(intro L;right;destruct Normal as [N|N];[lia|exact N]) Start Out) as (dst & Run & At).
 change (runsZ (Pnx (dP d)) [] R) with R in At.
 unfold retryRow in At. rewrite (lin3f34_rows.returned_runs _ _ _ _ _ _ Normal) in At.
 exists dst. exact (conj Run At).
Qed.
End lin3xu8_pass.

Module lin3xv4_prod.
Import List lin3e659_bound lin3e257_measured lin3e41_tow lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place
 lin3e35_kap lin3e504_hist lin3e716_iter lin3xt2_prod.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation siteR := lin3xs4_stop.siteR.
Local Opaque wideMarker rootDate rearAfter upperP lastTurn.
Section Product.
Variable n0:nat.
(* The same two or more rows for every contact, including depth zero. *)
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Local Notation P := (upperP k).
Definition rowsAt i (f:lin3f27_link.front) (B:list run->list run) : Prop :=
 let T0:=dP (profile k i) in exists gr fl b,gr<=9*T0 /\
 lin3xv4_link.stackRead (Pnx P) true b (2+i) gr f fl B.
Theorem to_contact i mm R B :
 let T0:=dP (profile k i) in k=i+6 -> (64<=lin3e83_law.pK k)%Z -> lin3xs4_stop.stopAt n i mm -> WalkG n0 R -> rowsAt i (gF R) B ->
 forall (c:Q*tape) X,siteR n (rearG n0 R (B X)) c ->
 exists M fl q' e,c -[tm]->+ e /\ 2*T0+1<=q'<=16*T0 /\ lin3v14_face.capF n i M /\
 lin3i44_tape.atGM M (S n) (12+Z.of_nat i) T0 (fl,3) q' X e.
Proof.
 intros T0 K P64 (M & fr & qe & h & Lv & Nf & Hh' & (W1 & W2) & Cap) (U0 & Wk) (gr & fl & b & Gz & Lk) c X Site.
 assert (Mm:S q<=mm<=S (S q)) by (destruct Lv as [(-> & _)|(-> & _)];lia).
 assert (Ge:6<=k) by lia.
 assert (Uq:gU R<q) by (pose proof (proj1 (lin3f18_sweep.root_before k Ge));lia).
 assert (Last:lin3xf5_scan.lastFits d r (mm-1)).
 { destruct Lv as [(-> & _)|(-> & Fit & _)].
   - replace (S q-1) with q by lia. left. exact (lin3w23_marker.last_marker k Ge P64).
   - replace (S (S q)-1) with (S q) by lia. exact Fit. }
 pose proof (Wk mm Mm Last) as Wk0.
 assert (At:exists mid,c -[tm]->+ mid /\ lin3i03_meter.metAt M (S n) (lin3i47_metfront.frontR 9 P fr (qe+savedCount d r (gU R) (gH R) (mm-gU R)))
   (den (rearAfter d r (gU R) (gH R) (mm-gU R) (gB R (B X)))) mid).
 { destruct Lv as [(-> & LP)|(-> & _ & LP)];destruct (LP _ c Site) as (mid & Run & At);exists mid;(split;[exact Run|]);unfold rearG in At.
   - replace (S q-gU R) with (S (q-gU R)) by lia.
     replace (savedCount d r (gU R) (gH R) (S (q-gU R))) with (wideMarker d r q) by (unfold savedCount;replace (gU R+(q-gU R)) with q by lia;reflexivity).
     refine (lin3i03_meter.met_weaken _ _ _ _ _ _ _ At). intros s E. exists 3. exact E.
   - match type of At with context[lin3e716_rear.putRear _ _ _ _ (rearAfter _ _ ?a ?m _ ?B0)] => destruct (lin3i47_put.put_rear d r a m q B0 ltac:(lia)) as (Ew & Es) end.
     rewrite Es,<-Ew. exact At. }
 destruct At as (mid & Run1 & At).
 set (g:=lin3xt2_prod.walkB n0 R) in *.
 destruct (lin3w11_size.front_budget n i qe h K Hh' W1 W2) as (S1 & _ & Lo0 & Hi0). cbv zeta in S1,Lo0,Hi0. fold T0 in S1,Lo0,Hi0.
 pose proof (lin3v05_step.limit_top k i K) as Lu. fold T0 in Lu. change (Pnx (PK k)) with P in Lu.
 pose proof (lin3i48_shape.lift_contact k i) as Sc.
 pose proof (lin3i49_form.lift_le (2+i) (Pnx P)) as Rf. rewrite Sc in Rf. fold T0 in Rf.
 assert (Bh:qe+g<=5*T0).
 { unfold g,lin3xt2_prod.walkB. clear - Hi0 U0. lia. }
 assert (Bl:2*T0+2<=qe+(mm-gU R)*(P+3)).
 { pose proof (Nat.mul_le_mono_r (q-rootDate k) (mm-gU R) (P+3) ltac:(clear - Mm U0;lia)) as H. clear - H Lo0. lia. }
 pose proof (lin3i49_form.limit_mono P (Pnx P) ltac:(unfold Pnx;clear;lia)) as LM.
 destruct (lin3xv4_link.sweep qe ((mm-gU R)*(P+3)) g X Lk At
   ltac:(rewrite Sc;fold T0;clear - S1;lia) ltac:(clear - Bh Lu LM S1 Gz;lia)
   (fun s=>Wk0 fr qe s Nf ltac:(clear - S1 Rf;lia) ltac:(fold g;clear - Bh Lu Rf;unfold Pnx in Rf;lia))) as (e & q' & Run2 & Hi & Lo & End).
 rewrite Sc in End. replace (10+Z.of_nat (2+i))%Z with (12+Z.of_nat i)%Z in End by (clear;lia).
 exists M,fl,q',e. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run2)|].
 split;[clear - Gz Lo Hi Bl Bh;lia|]. split;[exact Cap|exact End].
Qed.
End Product.
End lin3xv4_prod.

Module lin3xv4_entry.
(* The entry over a mixed list of rows, in which any row may lean, for every level k = z+7.
   PassL B : from the entry's caller state to row two's turn, the rows from three up leave the runs B R (a map on the free suffix).
   two_top : the entry's run up to row two's turn over any B that passes. *)
Import lin3r_rules lin3e221_loop lin3e20_zone lin3e41_tow.
Local Notation leaders := lin3e763_chain.leaders.
Local Notation run := lin3b2_rle.run.
Section Entry.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation T := (dP (profile k (S z))).
Hypothesis Kz : k=z+7.
Definition PassL (B:list run->list run) : Prop := forall R c,
 lin3e650_root.callerState n (leaders k (S z)) (profile k (S z)) (lin3e584_plan.amount k (S z)) R 10 [] c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (B R) dst.
(* The top's word, its tail and the range of its index, from either kind of entry. *)
Theorem two_top B (src:Q*tape) : PassL B -> lin3v05_end.entW n0 z src ->
 exists mid w R,src -[tm]->+ mid /\ lin3e729_inner.beforeTwo n (B (runsZ T w R)) mid /\
  lin3f49_tail.tenFull k z w /\ lin3f49_tail.contactTail k (S z) R.
Proof.
 intros Ps (ic & b & u & gd & A).
 destruct (lin3f49_tail.history_v (ic:=ic) n b u gd _ (S z) src ltac:(clear - Kz;lia) A) as (c & R & w & P0 & C & Full & St).
 destruct (Ps _ c (lin3e666_tail.clock_flexible _ _ _ _ R 10 w c _ [] C eq_refl)) as (d2 & Run & At).
 exists d2,w,R. exact (conj (progress_evstep_trans _ _ _ _ P0 Run) (conj At (conj Full St))).
Qed.
End Entry.
End lin3xv4_entry.

Module lin3xv6_cover.
(* A paid row reaches the toll before its deadline. *)
Import List lin3e221_loop lin3xv6_kind.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e671_law.rootDate.
Definition paid (k j:nat) : Prop := rU k j<>rM k j /\ (rowToll k j<=price k j)%Z.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Lemma c24 : 24<=C. Proof. pose proof (lin3x05_shape.root_big n z Kz) as B. clear - B. lia. Qed.

End Cover.
End lin3xv6_cover.

Module lin3xw4_row.
(* A row whose price is past the slot marker, at row j of level k.
   landing_of : the landing at size P - 1 exists for such a price up to 9 X. *)
(* the landing at size P - 1 exists from 8 X + 11 P + 95 on *)
Import lin3e41_tow.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Opaque lin3e227_upper.tollL lin3xu0_row.rD.
Theorem landing_of P y : RegSz P -> 8*4^Z.of_nat P+11*Z.of_nat P+95<=y -> 100*y<=900*4^Z.of_nat P -> lin3xw4_visit.landing P y.
Proof.
 intros R Lo Hi. pose proof (proj1 R) as Big. pose proof (lin3h78_wide.toll_form _ R) as T. pose proof (lin3h78_wide.ap_form _ R) as A.
 pose proof (lin3e108_end.UKg_gen (P-1) ltac:(lia)) as U. rewrite lin3e108_end.UKg_C in U. change (lin3d25_window.UoN (P-1)+lin3s6_kd.KdC (P-1)) with (tollL (P-1)) in U.
 pose proof (lin3e9_inv.AP_closed (P-1) ltac:(lia)) as B. pose proof (lin3xe3_num.kap_small (P-1)) as Kp. pose proof (lin3e35_hcr.pow4_L (P-1)) as L. replace (S (P-1)) with P in L by lia.
 split;[lia|]. split;lia.
Qed.
Section Row.
Variables (k j:nat).
Hypothesis K : (6<=k)%nat.
Hypothesis J : (j+4<=k)%nat.
Local Notation d := (rD k j).
Local Notation P := (dP (rD k j)).
Lemma row_scale : (2<=dh d)%nat /\ (3*dh d+4<=P)%nat.
Proof. pose proof (proj1 (lin3xw4_res.row_seeded k j K J)) as B. split;[|exact B]. destruct j as [|[|z]];[change (2<=k+7)%nat|change (2<=k+9)%nat|change (2<=lin3e270_range.span k (lin3e584_row.rowIndex z))%nat;unfold lin3e270_range.span];lia. Qed.
End Row.
End lin3xw4_row.

Module lin3xw7_ready.
(* The last date is at least 49. Successive deadlines transport that
   lower bound through every row, including the first two. *)
Local Notation rU := lin3xu0_row.rU.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Theorem floor52_6 k j : 6<=k -> j+5<=k -> 52*4^(k-5-j)<=rU k j+3.
Proof.
 intros K J. exact (lin3xw7_clock.from_last k (rU k)
   (fun i=>proj1 (lin3xu0_row.date_stop k (S i) K))
   (lin3xw3_low.date_floor6 k (k-5) K ltac:(lia)) j J).
Qed.
Theorem row_clear6 k j u : 6<=k -> j+5<=k -> rU k j<=u -> lin3f56_lean.clearOK (rD k j) (rR k j) u.
Proof.
 intros K J U. assert (J4:j+4<=k) by lia.
 exact (lin3xw7_clock.clear_after (rD k j) (rR k j) k (S j) (rU k j) u ltac:(lia) ltac:(lia)
   (lin3xu0_row.row_size k j K J4) (lin3xu0_row.row_lam k j K J4)
   (lin3xu0_row.row_kap k j K J4) (lin3xu0_row.row_plain k j K J4)
   (lin3xw7_clock.at_row k j _ (floor52_6 k j K J)) U).
Qed.
End lin3xw7_ready.

Module lin3xx7_law.
(* At an unpaid date the row starts with the chosen slot and the
   suffix. The remaining visits start at the next date. *)
(* The state *)
Import lin3r_rules lin3b2_rle.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Definition lawRow k j (m:nat) (S0:list run->list run) (T:list run) : list run := afterPasses (rD k j) (rR k j) (S (rU k j)) (rU k j/2) m (S0 T).
End lin3xx7_law.

Module lin3xy4_law.
(* The date and the clear marks of a row j with j + 5 <= k, no bound asked of the date. *)
(* What every date of the row needs, with no bound asked of the date. *)
Import lin3r_rules.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lin3e9_unit.AP.
Lemma floor_of k j : 6<=k -> j+5<=k -> 49<=rU k j.
Proof. exact (lin3xw3_low.date_floor6 k j). Qed.
Lemma clear_of k j : 6<=k -> j+5<=k -> forall u,rU k j<=u -> lin3f56_lean.clearOK (rD k j) (rR k j) u.
Proof. intros K J u U. exact (lin3xw7_ready.row_clear6 k j u ltac:(lia) J U). Qed.
End lin3xy4_law.

Module lin3xy4_raise.
(* A replacement starts one date later, a retained row at its original date.
   Both take one extra turn by the same saved-marker rule. *)
Import lin3e41_tow lin3e570_row lin3e672_lean lin3xu0_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Opaque rowIn lin3xu0_row.rD lin3xu0_row.rR lin3xu0_row.rU lin3xu0_row.rM.
Section Row.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
(* Retaining a paid slot allows one extra turn, including when the
   starting date and original deadline coincide. *)
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Lemma raise_retained T : Good k j -> canRaise k j ->
 walks P (rowIn d r m) [] (lin3xv4_state.erowB k j false T) []
                         (lin3xv4_state.erowB k j true T).
Proof.
 intros G R. destruct (lin3xu0_row.date_stop k j K) as (Um & _ & Old).
 exact (lin3e771_retry.paid_pass d r (S j) u m T
   (extra_ready k j K J R) Old Um (extra_paid k j G R)).
Qed.
End Row.
End lin3xy4_raise.

Module lin3ya6_gone.
(* Marker zero on the extra visit to row two under an occupied root. *)
Import lin3e671_law lin3e668_law lin3e223_place.
Local Notation rM := lin3xu0_row.rM.
Local Opaque lin3e671_law.rootDate.
Theorem raised_two k : 6<=k -> rootDate k mod 4=3 -> 16<=rootDate k -> (lin3x05_guard.contact k<=15*4^Z.of_nat (upperP k))%Z -> lin3xu0_state.raisedOK k 0.
Proof.
 intros K M L X. pose proof (lin3xu0_row.row_is k 0 K ltac:(lia)) as R.
 pose proof (lin3exv_dates.extra_root k _ _ K R M ltac:(lia)) as Lk. unfold lin3xu0_state.raisedOK. cbv zeta. change (rM k 0) with (S (finalCall (rootDate k))).
 refine (lin3exv_edge.extra_total k 0 _ _ _ _ K R _ Lk _).
 - unfold finalCall. assert (1<=(rootDate k-12)/4) by (apply Nat.div_le_lower_bound;lia). clear - H;lia.
 - exact X.
Qed.
End lin3ya6_gone.
