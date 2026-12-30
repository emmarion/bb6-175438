(* 20 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_f84_kind d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e110_to_e766_turn e122_to_i44_rear e12_to_e12_place
 e134_to_i06_rear e137_to_e293_walk e206_to_e482_bill e206_to_e618_low e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate
 e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry e318_to_i23_rows
 e331_to_e709_stage e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e407_to_e490_ten
 e40_to_e273_merge e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e494_to_h10_route e495_to_e498_short e516_to_e581_gate
 e540_to_e559_prefix e556_to_i44_tape e558_to_e583_call e573_to_e601_four e595_to_e595_mass e623_to_w03_size e702_to_xd9_head
 e724_to_xv5_poly e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e83_to_e105_model e84_to_e734_frozen e9_to_e16_pi f01_to_xw2_walk f10_to_f10_stage
 h17_to_x17_mark h90_to_h90_root i38_to_x03_budget r_to_t_count.
From L3 Require lin3f80_f26_generic lin3x75_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Notation freeAtT := lin3h07_young.freeAtT.

Module lin3v20_mid.
Import Znumtheory Zpow_facts lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Import lin3e631_shape lin3e626_kind.
Lemma far_window kd e C2 rho : 2<=e ->
 let sk:=returnKind kd in let pk:=returnWidth kd e in
 let s:=nextKind sk rho in let p:=nextSize sk pk (S C2) rho in
 (forall one, s<>Swept one) /\ C2+e<=p<=C2+e+2.
Proof.
 intro H. cbv zeta. destruct kd;cbn [returnKind returnWidth nextKind nextSize];
  unfold lin3e292_choose.sizeAt,lin3e292_choose.heightAt,lin3e292_choose.widthAt,
    lin3e292_end.extent,lin3e366_train.sizeD,lin3e233_train.z3;
  destruct (Nat.even rho);cbn [negb];(split;[discriminate|lia]).
Qed.
End lin3v20_mid.

Module lin3x03_root.
(* The saved root row and the state after its remaining paid turns. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3h15_e504_hist lin3h16_e512_turn lin3h17_e546_gate
 lin3h18_cycle.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
(* the root's dates: it is seen from CR on, with first marker h, and can be kept at every later turn *)
Definition readyAt (n CR h:nat) : Prop :=
 lin3h05_origin.first_dateO true (level n)<=CR /\ (forall t,lin3e716_iter.canKeep (d0 n) (r0 n) (CR+t) (lin3e716_iter.savedCount (d0 n) (r0 n) CR h t)) /\ CR<lastTurnL (level n).
Definition refusedAt (n CR h:nat) (B:list run) (c:Q*tape) : Prop :=
 let QL:=lastTurnL (level n) in
 lin3h07_young.freeAtT n (lin3e766_roll.afterPasses (d0 n) (r0 n) CR h QL B) QL [] c /\
 lin3e664_solid.intact (d0 n) (r0 n) QL (lin3e716_iter.savedCount (d0 n) (r0 n) CR h (QL-CR)).
End lin3x03_root.

Module lin3xf3_amount.
(* The same price pays for the next row on both lines. *)
Import Znumtheory Zpow_facts lin3h15_base lin3e41_tow lin3h17_e557_band lin3e42_fast lin3e255_tick lin3e288_class lin3e41_fin lin3e39_inst lin3e38_fin
 lin3e259_index lin3e223_place lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_cut lin3h17_e546_gate lin3h22_values lin3e230_cost
 lin3e288_reserve.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Theorem over_thirdL ka u : 4<=ka -> rootLimit ka (4*S (S u)+2) ->
 (0<=thirdGap (upperP ka) (far ka (2*S u+2) (refund ka (2*u+2))))%Z.
Proof.
 intros K L.
 assert (R:rich (upperP ka) (refund ka (2*u+2))).
 { apply (@lin3h18_call.refund_rich4 LINE_ ka (2*u+2) K). exact (prior_limit ka (2*(2*u+2)+3) (4*S (S u)+2) K ltac:(lia) L). }
 rewrite far_save.
 pose proof (@lin3h17_e557_band.actual_range LINE_ ka (2*(2*S u+2)) (2*S u+2) (4*S (S u)+2) K ltac:(lia) L
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A _].
 pose proof (@lin3h17_e557_band.actual_range LINE_ ka (2*(2*S u+2)+1) (S (2*S u+2)) (4*S (S u)+2) K ltac:(lia) L
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as [_ B].
 pose proof (max_width _ (root_ok ka ltac:(lia))) as M. change (4*M2K ka<=4^Z.of_nat (upperP ka))%Z in M.
 apply rich_gap;[exact (regA_PL ka 1 ltac:(lia))|exact R|exact A|lia].
Qed.
End Line.
End lin3xf3_amount.

Module lin3v20_tail4.
Import lin3r_rules lin3h05_origin lin3e221_loop lin3e227_relay lin3e224_class.
Lemma large_line o n Q : first_dateO o (level n)<=Q ->
 largeExp (level n) (nextEight (indexO o Q+8)) (twoExtra (S (S (countO o Q)))).
Proof.
 intro L.
 apply correct_dateO in L. unfold largeExp,nextEight,twoExtra,indexO,countO. lia.
Qed.
End lin3v20_tail4.

Module lin3x03_tape.
Import Individual62 lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e331_unit lin3e714_reserve lin3e594_prefix lin3e725_tag
 lin3f10_guard lin3f27_link lin3h97_link lin3e714_train lin3i42_link lin3i03_meter.
Definition settle (fr:front) := match fr with FV=>FE | f=>f end.
Definition slack (fr:front) := match fr with FV=>1 | _=>0 end.
Definition enteredF (M:Z) m (fr:front) (q c:nat) (Rr:list run) (dst:Q*tape) : Prop :=
 metAt M m (stateG 9 (upperP (S m+2)) (fr,c)  q) (den Rr) dst.
(* Only KV needs a saved marker. On the other two heads, an empty
   list leaves the residue for the first row to read. *)
Theorem met_entered_frontF M m fr q c' d r u sc (B:list run) (src:Q*tape) :
 let P:=upperP (S m+2) in
 dP d=P -> 128<=P -> pricesFit d r u sc -> (fr=FV -> c'=3 /\ 0<sc) -> 64<=q -> q+1+sc<=limit P ->
 enteredF M m fr (q+slack fr) c' (trailRuns (passGaps d r u sc) B) src ->
 exists dst,src -[tm]->* dst /\ metAt M m (lin3i47_metfront.frontR 9 P (settle fr) (q+sc)) (den B) dst.
Proof.
 intros P Ed P0 [Len Tg] V Q Lim En. rewrite Ed in Tg.
 set (gs:=lin3e594_prefix.passGaps d r u sc) in *.
 assert (Ok:gapsOKG (fr,c') (length gs)).
 { rewrite Len. destruct sc,fr;try exact I. left. exact (proj1 (V eq_refl)). }
 assert (A:slack fr<=1) by (destruct fr;cbn [slack];lia).
 destruct (lin3i08_root.met_gaps M m (fr,c') (q+slack fr) gs B src P0 Tg ltac:(lia)
   ltac:(rewrite Len;fold P;lia) Ok En) as (dst & Run & Me).
 exists dst. split;[exact Run|]. rewrite Len in Me.
 refine (met_weaken _ _ _ _ _ _ _ Me). intros s Hit.
 replace (q+slack fr+sc-gapAdjG (fr,c') sc) with (q+sc) in Hit
   by (destruct sc,fr;cbn [slack gapAdjG fst];try lia;destruct (V eq_refl);lia).
 destruct sc,fr;try (eexists;exact Hit).
 - destruct (V eq_refl). lia.
 - destruct (V eq_refl) as (-> & _). exists 3. exact Hit.
Qed.
End lin3x03_tape.

Module lin3x07_short.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e227_relay lin3h05_origin.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Section Short.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition qeShort : nat := 3*PK ka+10+u2*(PK ka+3)+dd.
End Short.
End lin3x07_short.

Module lin3f18_sweep.
(* The three basic root choices give a retained row and the prices of its initial markers. *)
(* the root date and the one after lie before the last date *)
Import Individual62 lin3e9_unit lin3e35_kap lin3e41_tow lin3e257_measured lin3e259_index lin3e504_hist lin3e573_order lin3e653_find lin3e669_align
 lin3e669_origin lin3e671_law lin3e675_zero lin3e695_law lin3e696_last lin3e699_guard
 lin3e716_iter lin3e716_seed lin3e717_digits lin3e719_init.
Local Opaque rootDate valueAt lastTurn.
Lemma root_before k : 6<=k -> S (rootDate k)<lastTurn k /\ rootDate k<P0K k.
Proof.
 intro K. pose proof (lin3e699_bound.root_margin10 k K).
 pose proof (lin3f16_older.last_small k). lia.
Qed.
End lin3f18_sweep.

Module lin3v13_scan.
Import Arith List ZArith NArith Lia Individual62 ES_v3 lin3b2_rle lin3e41_tow lin3e108_l1 lin3e659_bound lin3e714_reserve lin3e714_train lin3e716_iter
 lin3e725_tag lin3e727_six lin3e93_sweep lin3i03_meter ListNotations.
Local Open Scope nat_scope.
Local Opaque wideMarker.
Definition endF mg P (tight:bool) y e :=
 if tight then margin mg (p4 P) KV 1 (S y) 3 e else funding mg false P y 3 e.
Definition tightAt := lin3f80_f26_generic.tightC.
Definition guardsV := lin3f80_f26_generic.rowGuards.
Theorem rewind_v d r u0 (Hrow:lin3h97_row.rowOK d r u0) mg u m t :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> guardsV d r u m t ->
 forall (f:bool) w b s,64<=w -> w+t*(P+3)+m+1<=limit P+savedCount d r u m t ->
 funding mg f P w b s ->
 exists obj len e y,StepM s obj len e /\
  match t with
  | 0=>funding mg f P y b e
  | S a=>endF mg P ((match a with 0=>negb f | S _=>true end) && tightAt d r u m) y e
  end /\
  y+savedCount d r u m t=w+t*(P+3)+m /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros P R U Can f w b s Q L A. destruct Hrow as (L0 & Ln & Hp & Hm & He).
 destruct (lin3f80_f26_generic.row_rewind true mg R d r u0 L0 Ln Hp Hm He u m t U Can f w b s Q ltac:(cbn [lin3f80_f26_generic.extraC];fold P;lia) A) as (o & l & e & y & Run & M & Y & D).
 exists o,l,e,y. split;[exact Run|]. split;[destruct t;exact M|]. split;[destruct t;cbn [lin3f80_f26_generic.extraC] in Y;fold P in Y;lia|exact D].
Qed.
(* the ends of rewind_v without its case split: front FE at size y, or FV one step later; rewind_front : from any front but FV; rewind_read : with the
   reading of what lies below the row (B), which grows by at most gr *)
Definition endsAt mg P y e := margin mg (p4 P) KE 1 y 3 e \/ margin mg (p4 P) KV 1 (S y) 3 e.
Lemma rewind_front d r u h t mg fr w b s : let P:=dP d in let y:=w+t*(P+3)+h in
 0<t -> lin3f10_guard.rOK mg -> lin3h97_row.rowOK d r u -> fr<>lin3f27_link.FV -> guardsV d r u h t -> 64<=w -> y+1<=limit P ->
 margin mg (p4 P) (lin3f27_link.fK fr) (match fr with lin3f27_link.F1=>0 | _=>1 end) (w+savedCount d r u h t) b s ->
 exists o l e,StepM s o l e /\ endsAt mg P y e /\ forall B,den (rearAfter d r u h t B) 0inf=o (den B 0inf).
Proof.
 intros P y T0 R0 Ok Nf Gd Lo Hi H. unfold y in *. clear y. destruct t as [|a];[lia|].
 assert (M:funding mg (match fr with lin3f27_link.F1=>true | _=>false end) P (w+savedCount d r u h (S a)) b s) by (destruct fr;[exact H|exact H|congruence]).
 destruct (rewind_v d r u Ok mg u h (S a) ltac:(unfold lin3f10_guard.rOK in R0;lia) (le_n u) Gd _ (w+savedCount d r u h (S a)) b s ltac:(lia) ltac:(fold P;lia) M) as (o & l & e & y & Run & E & Sz & De).
 fold P in Sz,E. replace y with (w+S a*(P+3)+h) in E by lia. exists o,l,e. split;[exact Run|]. split;[destruct (_ && _)%bool;[right|left];exact E|exact De].
Qed.
Theorem rewind_read d r u h t mg fr w b s (B:list run->list run) gr Post : let P:=dP d in let y:=w+t*(P+3)+h in
 0<t -> lin3f10_guard.rOK mg -> lin3h97_row.rowOK d r u -> fr<>lin3f27_link.FV -> guardsV d r u h t -> 64<=w -> y+1<=limit P ->
 margin mg (p4 P) (lin3f27_link.fK fr) (match fr with lin3f27_link.F1=>0 | _=>1 end) (w+savedCount d r u h t) b s ->
 (forall e,endsAt mg P y e -> exists o l e' q',StepM e o l e' /\ Post q' e' /\ y<=q'+1 /\ q'<=y+gr /\ forall T,den (B T) 0inf=o (den T 0inf)) ->
 exists o l e' q',StepM s o l e' /\ Post q' e' /\ y<=q'+1 /\ q'<=y+gr /\ forall T,den (rearAfter d r u h t (B T)) 0inf=o (den T 0inf).
Proof.
 intros P y T0 R0 Ok Nf Gd Lo Hi H Rd. destruct (rewind_front d r u h t mg fr w b s T0 R0 Ok Nf Gd Lo Hi H) as (o1 & l1 & e1 & Run1 & E & D1).
 destruct (Rd e1 E) as (o2 & l2 & e2 & q' & Run2 & M & A1 & A2 & D2). exists (fun T=>o1 (o2 T)),(l1+l2),e2,q'.
 split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M|]. split;[exact A1|]. split;[exact A2|]. intro T. rewrite D1,D2. reflexivity.
Qed.
(* a reading with exact growth, in the form that rewind_read asks for *)
Lemma at_size s y gr (Post:nat->_->Prop) (D:_->Prop) : (exists o l e,StepM s o l e /\ Post (y+gr) e /\ D o) -> exists o l e q',StepM s o l e /\ Post q' e /\ y<=q'+1 /\ q'<=y+gr /\ D o.
Proof. intros (o & l & e & Run & M & De). exists o,l,e,(y+gr). split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|exact De]. Qed.
End lin3v13_scan.

Module lin3v15_empty.
Import Individual62 lin3e9_unit lin3e38_sz lin3e41_tow lin3e227_upper lin3e525_tick lin3e9_inv lin3e223_place lin3e257_measured
 lin3e259_index lin3e671_law lin3e720_land lin3e93_sweep.
Definition heldRow b k C (v:lin3e257_budget.fields) : lin3e257_budget.fields :=
 let '(n,G,_,g):=v in
 (n,sixGap (upperP k),Some (lin3e716_empty.extraPay (lowD k 3) (@lin3h15_e504_hist.due b k 0) C (markerAt 2 C) G),g).
Lemma hold_cap P (G:N) a :
 RegSz P -> (64*p4 P+4<=Z.of_N G)%Z -> (0<=a<=AP P)%Z ->
 (Z.of_N (lin3e288_reserve.hold P G a)=Z.of_N G-4+4*a-(KR P+tollL P) /\
  Z.of_N G-4-64*p4 P<=Z.of_N (lin3e288_reserve.hold P G a)<=Z.of_N G)%Z.
Proof.
 intros R Lo [A0 A1]. destruct (lin3f54_fee.cost_band P R) as [[C0 C1] _].
 pose proof (KR_R P R) as K. pose proof (UK_R P R) as U'. pose proof (AP_R P R) as Ap.
 pose proof (L_A P R) as L. pose proof (n_A P R) as N.
 unfold lin3e288_reserve.hold,gz. unfold tollL in *.
 revert Lo C0 C1 K U' Ap L N A0 A1.
 generalize (lin3d25_window.UoN P+lin3s6_kd.KdC P)%Z,(KR P),(AP P),(Z.of_N (lin3b1_jump.LpN P)),(4^Z.of_nat P)%Z,(p4 P),(Z.of_N G),(Z.of_nat P).
 intros u kr ap l x p g pp Lo C0 C1 K U' Ap L N A0 A1.
 rewrite Z2N.id by lia. split;lia.
Qed.
Lemma hold_res P (G:N) a :
 RegSz P -> (64*p4 P+4<=Z.of_N G)%Z -> (0<=a<=AP P)%Z ->
 lin3e105_skel.rN (lin3e288_reserve.hold P G a)=lin3e105_skel.rN G.
Proof.
 intros R Lo A. destruct (hold_cap P G a R Lo A) as [E _].
 destruct (lin3f54_fee.cost_band P R) as [_ Cm].
 apply Z.mod_divide in Cm;[|lia]. destruct Cm as [c Cm].
 unfold lin3e105_skel.rN. f_equal. apply N2Z.inj. rewrite !N2Z.inj_mod. change (Z.of_N 4) with 4%Z.
 rewrite E,Cm.
 replace (Z.of_N G-4+4*a-c*4)%Z with (Z.of_N G+(a-1-c)*4)%Z by ring.
 apply Z_mod_plus_full.
Qed.
End lin3v15_empty.

Module lin3v18_second.
Import lin3e573_order lin3e657_gap lin3e668_law lin3e41_tow lin3e9_unit lin3e34_tr lin3e671_law lin3e570_row.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Opaque rootDate.
Local Transparent lin3e570_row.rowPrice.
Lemma price_gap d r x :
 Z.to_N (KR (dP d)+4-3*rowPrice d r x)=gapAt d r (S x) (x/2).
Proof.
 unfold lin3e657_gap.gapAt,lin3e570_row.rowPrice,lin3e573_order.valueAt. rewrite Nat.sub_succ,Nat.sub_0_r. reflexivity.
Qed.
Local Opaque lin3e573_order.valueAt lin3e570_row.rowPrice.
End lin3v18_second.

Module lin3v09_root.
Import lin3e221_loop lin3e540_touch lin3e20_asc lin3e570_row lin3e548_cut lin3e504_hist lin3e257_measured lin3e525_relay lin3e669_origin
 lin3e34_tr lin3e672_lean lin3e525_plan lin3e20_zone.
Lemma walk_tail C x w R pre B post T :
 runsZ C w R=runsZ C pre B -> walks C x pre B post T -> walks C x w R post T.
Proof.
 intros E W X G s m A F V l. unfold lin3e30_carry.WalkResult,Arr,denZ at 1. rewrite E. exact (W X G s m A F V l).
Qed.
End lin3v09_root.

Module lin3e669_scan.
(* A ledger with h saved markers is rewritten with h+1 prices. Both
   scans use the first h. A short contact also lands the last price
   here, while a high contact takes it to the next smaller width. *)
Import lin3e9_unit lin3e34_tr lin3e41_tow lin3e525_pass lin3e525_tick lin3e15_ucls lin3e38_sz
 lin3e570_row lin3e573_order lin3e594_prefix lin3e259_index lin3e669_align lin3e664_solid lin3e544_head lin3e530_ledger.
Local Opaque KR AP.
Lemma scan_prefix d r u h q :
 let P:=dP d in let a:=rowIn d r u in let rs:=saved d r u h in
 lin3e664_prefix.viable d r -> h<=u -> h<=q ->
 (forall i,i<q -> (dlo d<=valueAt d r u i<=AP P)%Z) ->
 (forall i,i<q -> (dlo d<=valueAt d r u i<=AP P)%Z -> LandG (dcl d) P (Z.to_N (valueAt d r u i))) ->
 (forall v,(dlo d<=v<=AP P)%Z -> (4100<=KR P+4-3*v)%Z) /\
 Forall (fun v=>(dlo d<=v<=AP P)%Z) rs /\
 Forall (fun v=>(dlo d<=v<=AP P)%Z /\ LandG (dcl d) P (Z.to_N v)) (saved d r (S u) q) /\
 lastPaid P a rs=valueAt d r u h /\ removelast (newL P a rs)=saved d r (S u) h /\ intact d r (S u) h.
Proof.
 intros P a rs V Hu Hq Now Land. pose proof V as (D & Reg & Cap & _).
 assert (Gap:forall v,(dlo d<=v<=AP P)%Z -> (4100<=KR P+4-3*v)%Z).
 { pose proof (proj2 (proj2 (lin3e316_wide.wide_bounds P Reg))) as Min. intros v Hv. lia. }
 split;[exact Gap|]. split.
 - unfold rs,saved,ledger,tagged. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   split;[exact (floor_value d r (u-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (u-1) i u i D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _))
     (proj2 (Now i ltac:(lia)))).
 - split.
   + unfold saved,ledger,tagged. replace (S u-1) with u by lia.
     rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     pose proof (Now i ltac:(lia)) as Bd. exact (conj Bd (Land i ltac:(lia) Bd)).
   + pose proof (proj1 (proj2 D)) as L.
     split;[exact (last_ledger _ _ _ L u h P Hu)|]. split;[exact (drop_ledger _ _ _ L u h P Hu)|].
     exact (lin3e664_prefix.intact_prefix d r u h V (fun i I=>Now i ltac:(lia))).
Qed.

Theorem scan_core d r u h :
 let P:=dP d in let a:=rowIn d r u in let rs:=saved d r u h in
 lin3e664_prefix.viable d r -> h<=u ->
 (forall i,i<=h -> (dlo d<=valueAt d r u i<=AP P)%Z -> LandG (dcl d) P (Z.to_N (valueAt d r u i))) ->
 (valueAt d r u h<=AP P)%Z ->
 lin3xd0_row.shortScan d a rs /\ lastPaid P a rs=valueAt d r u h /\
 removelast (newL P a rs)=saved d r (S u) h /\ intact d r (S u) h.
Proof.
 intros P a rs V Hu Land X. pose proof V as (D & Reg & Cap & _).
 assert (Now:forall i,i<S h -> (dlo d<=valueAt d r u i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r u i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r u i u h D Cap ltac:(lia) Hu (le_n _) ltac:(lia)) X). }
 destruct (scan_prefix d r u h (S h) V Hu ltac:(lia) Now (fun i I=>Land i ltac:(lia)))
   as (Gap & Old & New & LP & Rest).
 split;[|exact (conj LP Rest)]. split;[exact D|]. split;[exact Reg|]. split;[exact Gap|].
 split.
 - split;[exact Old|]. unfold a,rs,rowIn,saved. rewrite rewrite_ledger by (exact (proj1 (proj2 D))||exact Hu). exact New.
 - fold P a rs in LP |- *. rewrite LP. exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (floor_value d r u h V Hu)).
Qed.
End lin3e669_scan.

Module lin3v12_mid.
Import lin3e15_ucls lin3e41_tow lin3e276_trail lin3e35_cst lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e11_inv
 lin3e20_asc lin3e20_zone lin3e27_merge lin3e27_law lin3e34_tr lin3e525_tick lin3e257_gate lin3e525_pass lin3e40_cross lin3e767_cross lin3e767_merge
 lin3e38_sz lin3e774_inside lin3e774_residue lin3e774_land.
Local Open Scope Z_scope.
Definition mergesAt d x :=
 let P:=dP d in let G:=(sixGap P-ue (dcl d))%N in
 forall a b, contactData P x G a b -> exists i m,merges P a b G i m /\ costData P x i m.
Lemma middle_at d x :
 LvD d -> RegSz (dP d) -> middle (dP d) x -> good (dP d) (dh d) (startT (dP d) x) -> mergesAt d x.
Proof. intros D R M Gd a b C. exact (middle_merge d x a b D R M Gd C). Qed.
Lemma mid_labels d r rs x s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in let E:=(2*S P+2)%nat in
 lin3xd0_row.shortScan d r rs -> lastPaid P r rs=x -> mergesAt d x ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 merges P a b h rho m /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L E Scan LP HM S0 R.
 destruct (lin3xd0_row.cross_short d r rs s n G Scan S0 R)
   as (Bs & a & b & HX & _ & CD & Labels).
 fold P in CD. rewrite LP in CD. destruct (HM a b CD) as (rho & m & M & O & A).
 fold P in M,O,A. change (sixGap P) with L in M.
 assert (EP:PEof P=E) by (unfold PEof,E;lia). rewrite EP in A.
 exists Bs,a,b,(L-ue (dcl d))%N,rho,m.
 exact (conj HX (conj M (conj Labels (conj O A)))).
Qed.
End lin3v12_mid.

Module lin3x05_three.
(* The merge condition holds for every x >= 0 at the root's residue with 15 A <= 352 X, X = 4^P, A = 4 x + 12 P + 16. Three ranges: 15 A <= 112 X, the middle one
   (lin3x05_good.first_good) and from 8 X + 3 P + 12 on, where the head goes back to the edge of the block first (lin3e773_lower.retry_merge). *)
Import lin3r_rules lin3e41_tow lin3e570_row lin3e548_cut lin3e504_hist lin3e257_measured lin3e9_unit lin3e504_class lin3e323_land lin3e594_prefix
 lin3e664_solid lin3e669_origin lin3e669_align lin3e525_tick lin3e772_index lin3e34_tr lin3e38_sz lin3e15_ucls lin3e9_inv lin3e530_ledger lin3e259_index
 lin3e573_order lin3e35_hcr lin3e127_toti lin3v12_mid lin3e774_residue.
Local Opaque lin3h15_e504_hist.due AP.
Lemma retry_at_merges d x : LvD d -> RegSz (dP d) -> (x mod mZ (dh d)=dc d)%Z -> lin3e773_lower.retryPrice d x -> mergesAt d x.
Proof.
 intros D R Res Pr a b C.
 destruct (lin3e773_lower.retry_merge d x a b (sixGap (dP d)-ue (dcl d))%N [] [] a b D R Pr Res
   (lin3e20_asc.crosses_nil _ _ _ _ (proj1 C)) C) as (j & m & H & rho & v & (_ & _ & Run) & M & Cost).
 exists rho,v. split;[|exact Cost]. split.
 - exact (proj1 (proj2 (lin3e17_valb.mergeB_ok _ _ _ _ _ _ _ _ 4100%N 0inf 0inf M ltac:(clear;lia)))).
 - intros g l rr Hg. refine (evstep_progress_trans _ _ _ _ (Run l _) _).
   exact (proj2 (proj2 (lin3e17_valb.mergeB_ok _ _ _ _ _ _ _ _ g l rr M Hg))).
Qed.
Lemma edge_at k x : let d:=lowD k 3 in 4<=k -> (x mod mZ (dh d)=dc d)%Z -> (0<=x)%Z -> (15*chargeAt (dP d) x<=352*4^Z.of_nat (dP d))%Z -> mergesAt d x /\ (x<=AP (dP d))%Z.
Proof.
 intros d K Dg X0 Hi. destruct (bottom_ready k K) as [V _]. pose proof V as (D & Reg & _). fold d in D,Reg. split.
 - destruct (Z_le_gt_dec (15*chargeAt (dP d) x) (112*4^Z.of_nat (dP d))) as [L|L].
   + apply (retry_at_merges d x D Reg Dg). split;[exact X0|]. left. exact L.
   + destruct (Z_lt_le_dec (chargeAt (dP d) x) (8*4^Z.of_nat (dP d)+3*Z.of_nat (dP d)+12)) as [H|H].
     * assert (Mi:lin3e774_residue.middle (dP d) x) by (split;[exact (Z.gt_lt _ _ L)|exact H]).
       exact (middle_at d x D Reg Mi (lin3x05_good.first_good k x ltac:(lia) Dg Mi)).
     * apply (retry_at_merges d x D Reg Dg). split;[exact X0|]. right. split;[exact H|exact Hi].
 - rewrite (AP_R _ Reg). pose proof (pow4_L (dP d)) as E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
   pose proof (A_big _ Reg). pose proof (n_A _ Reg). unfold chargeAt in Hi. lia.
Qed.
Definition mergePriceL (b:lin3h15_base.Line) k C :=
 let d:=lowD k 3 in let x:=valueAt d (@lin3h15_e504_hist.due b k 0) C (markerAt 2 C) in
 C mod 2=1 /\ mergesAt d x /\ (x<=AP (dP d))%Z.
End lin3x05_three.

Module lin3x05_guard.
Import Individual62 lin3e9_unit lin3e41_tow lin3e573_order lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e671_law.
Local Opaque rootDate valueAt.
Definition contact k := let C:=rootDate k in valueAt (lowD k 3) (due k 0) C (markerAt 2 C).
End lin3x05_guard.

Module lin3x08_tick.
Import lin3e41_tow lin3e257_measured lin3e9_unit lin3e103_asc lin3e323_land lin3e577_tick lin3e34_tr lin3e672_lean lin3e15_ucls lin3e259_index lin3e573_order.
Local Opaque lin3h15_e504_hist.due AP.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
Local Notation firstOverL := lin3h68_root.firstOverL.
Lemma goes_walk P r z w R : goesUp P r z w -> walks P r z R w R.
Proof. intros H X G s n S0 E B. exact (lin3e103_asc.ascR_WR P s n G z (Z.to_N X) w (H X s n G S0 E B) R). Qed.
Import lin3e570_row lin3e594_prefix lin3e664_solid lin3e525_tick.
Theorem short_scanL b k C :
 let d:=lowD k 3 in let r:=dueL b k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 4<=k -> firstOverL b k C -> (valueAt d r C m<=AP P)%Z ->
 lin3xd0_row.shortScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F Cap.
 exact (lin3e669_scan.scan_core d r C m (proj1 (lin3e669_origin.origin_ready b k K))
   (lin3e669_align.marker_bound C) (lin3h70_root.land_at b k C K F) Cap).
Qed.
End lin3x08_tick.

Module lin3x08_root.
Import Znumtheory Zpow_facts lin3e673_free lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3h05_origin lin3h15_e504_hist lin3h15_e525_plan lin3e41_tow
 lin3e20_zone lin3e34_tr lin3h15_e505_clock lin3e505_clock lin3h15_e505_step.
Local Open Scope nat_scope.
Local Notation kept := lin3e716_rear.kept.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Section Ready.
Variables (n:nat) (C:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation QL := (lastTurnL ka).
Hypothesis K : 5<=ka.
Definition onReady : lin3e636_ports.visitState := fun R u z c => C<=u /\ freeAtT n R u z c.
Lemma ready_split : lin3e666_tail.flexible up onReady.
Proof.
 intros R j z c T w [L H] E. exact (conj L (lin3x03_site.free_split n R j z c T w H E)).
Qed.
Theorem ready_walks : lin3h05_origin.first_dateO true ka<=C -> lin3e674_clock.walkingVisits (dP d0) (lin3e570_row.rowIn d0 r0) QL onReady.
Proof.
 intros Early R j t c w T B [L H] Act.
 rewrite lin3h70_root.bottom_cashL in Act by (clear - K;lia).
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 assert (FD:lin3h05_origin.first_dateO true ka<=j) by (exact (Nat.le_trans _ _ _ Early L)).
 destruct (lin3e673_free.walk_budgetO true n R j t c T w FD
   (lin3x03_budget.budget_beforeU n j K ltac:(clear - FD;lia) B) H Act) as (dst & Run & Fr).
 exists dst. split;[exact Run|]. split;[clear - L;lia|exact Fr].
Qed.
Theorem to_refusal m T z c B :
 lin3x03_root.readyAt n C m -> freeAtT n T C z c -> kept d0 r0 C m T z B ->
 exists dst,c -[tm]->* dst /\ lin3x03_root.refusedAt n C m B dst.
Proof.
 intros (Early & Keep & Late) Far Old.
 destruct (lin3h70_root.bottom_readyL true ka K) as [V Rap].
 destruct (lin3e771_walk.run_kept onReady d0 r0 C m T _ c _ QL ready_split (ready_walks Early) V Rap
   (lin3e695_base.root_lined ka (PeanoNat.Nat.lt_le_incl _ _ K)) Keep (conj (le_n _) Far) Old ltac:(clear - Late;lia))
   as (dst & Run & [_ At] & End).
 exists dst. exact (conj Run (conj At (proj1 End))).
Qed.
End Ready.
End lin3x08_root.

Module lin3x10_mergeroot.
Import Znumtheory Zpow_facts lin3r_rules lin3d25_window lin3e9_unit lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e34_tr lin3h15_base.
Local Open Scope nat_scope.
Section Mass.
Context {LINE_ : lin3h15_base.Line}.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due LINE_ (level n) 0).
Lemma half_marker C : S C/2=markerAt 2 C.
Proof. unfold lin3e259_index.markerAt. rewrite Nat.add_1_r. reflexivity. Qed.
(* Every marker before a missed or low contact has a price at most AP. *)
Lemma prices_before n C :
 5<=level n ->
 (lin3e573_order.valueAt (low n) (seed n) C (markerAt 2 C)<lin3e227_upper.tollL (upperP (level n)))%Z ->
 forall i,i<S C/2 -> (lin3e573_order.valueAt (low n) (seed n) C i<=AP (upperP (level n)))%Z.
Proof.
 intros K Price i I. rewrite half_marker in I.
 destruct (lin3h70_root.bottom_readyL LINE_ _ K) as [V Rap].
 exact (proj2 (lin3e695_edge.before_toll _ _ C _ V Rap (lin3e669_align.marker_bound C) Price i I)).
Qed.
End Mass.
End lin3x10_mergeroot.

Module lin3v13_root.
(* The root is chosen from its initial date and markers alone.
   The last return can be attached once it is known. *)
Import lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law lin3e716_iter lin3e725_tag lin3f18_sweep.
Local Opaque rootDate.
Definition readyO o k u m :=
 let d:=lowD k 3 in let r:=@lin3h15_e504_hist.due o k 0 in
 pricesFit d r u m /\ forall t,canKeep d r (u+t) (savedCount d r u m t).
Definition ready := readyO false.
End lin3v13_root.

Module lin3xb1_mid.
Import lin3e41_tow lin3e276_trail lin3e35_cst lin3e230_cost lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone
 lin3e34_tr lin3e276_enter lin3e525_tick lin3e257_gate lin3e672_lean lin3e230_enter lin3v12_mid.
Import lin3e223_place lin3e570_row lin3e594_prefix lin3e664_solid lin3e257_measured
 lin3e573_order lin3e259_index lin3e768_pass lin3x08_tick.
Local Opaque thirdGap further lin3h15_e504_hist.due.
(* An occupied root with a saved second word calls the next row. The
   child's walk and the returned gap describe the whole change. *)
Theorem mid_walkC b k C g gf R T :
 let d:=lowD k 3 in let r:=@lin3h15_e504_hist.due b k 0 in
 let P:=dP d in let m:=markerAt 2 C in let x:=valueAt d r C m in
 4<=k -> lin3h68_root.firstOverL b k C -> lin3x05_three.mergePriceL b k C ->
 (4100<=g)%N -> lin3e526_child.childReady (2*S P+2) (lin3e229_hit.hitValue P x (Z.of_N g)) ->
 (0<=thirdGap P gf)%Z -> walks (Pnx P) (further P x g gf) [] R [] T ->
 walks P (rowIn d r C) [lvOf P (saved d r C m,sixGap P,Some g,Some gf)] R
   [lvOf P (saved d r (S C) m,backGap P x g,None,None)] T /\ intact d r (S C) m.
Proof.
 intros d r P m x K F Price Hg W U Child.
 destruct Price as (_ & Mg & Cap). destruct (short_scanL b k C K F Cap) as (Scan & LP & RL & New).
 fold d r P m x in Scan,LP,RL,New. split;[|exact New].
 rewrite <-RL. refine (lin3e673_carry.parent_from P _ _ _ g gf x [] R [] T U _ Child).
 intros s n Y S0 E.
 destruct (mid_labels _ _ _ x s n Y Scan LP Mg S0 E) as (Bs & a & a' & h & rho & t & Path & M & L & O & Q).
 exact (lin3e526_child.child_from P x g gf _ _ s n Y Bs a a' h rho t
   (proj1 (proj1 Scan)) W Hg U Path M L O Q).
Qed.
End lin3xb1_mid.
